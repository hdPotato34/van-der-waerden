import DGridTable
import IntervalStep

/-! A degree-k cube predicting any one-slot completion. The root slot
uses a blank input, so there is no reindexing of the k letters. -/
noncomputable section
namespace Scales.Double.Grid
open Real Finset Scales.Upper Scales.Upper.Completion
open scoped BigOperators Classical

theorem diff_prod {ι : Type} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    {δ : ℝ} (hd : ∀ i ∈ S, |f i - g i| ≤ δ) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ S.card * δ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    have hw := ih (fun i hi => hd i (mem_insert_of_mem hi))
    have hf₁ := abs_of_nonneg (hf j).1
    have hg₁ := prod_nonneg (s := S) (f := g) fun i _ => (hg i).1
    have hg₂ := prod_le_one₀ (s := S) (f := g) (fun i _ => (hg i).1) (fun i _ => (hg i).2)
    rw [prod_insert hj, prod_insert hj, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    have hu (x y a b : ℝ) : x * a - y * b = x * (a-b) + (x-y)*b := by ring
    rw [hu]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, hf₁, abs_of_nonneg hg₁]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hf j).2).trans hw)
      ((mul_le_of_le_one_right (abs_nonneg _) hg₂).trans (hd j (mem_insert_self _ _)))

variable {p k n q : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

private lemma slope (hkp : k ≤ p) {i j : Fin k} (hne : j ≠ i) :
    ((j.val:F) - i.val) * ((j.val:F) - i.val)⁻¹ = 1 := by
  let a := (j.val:F) - i.val
  have h : a ≠ 0 := by
    intro he
    have hh := (ZMod.natCast_eq_natCast_iff' j.val i.val p).mp (sub_eq_zero.mp he)
    rw [Nat.mod_eq_of_lt (j.isLt.trans_le hkp), Nat.mod_eq_of_lt (i.isLt.trans_le hkp)] at hh
    exact hne (Fin.ext hh)
  have hc : a.val.Coprime p := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr h)) a.val_lt
  simpa only [ZMod.natCast_zmod_val] using ZMod.coe_mul_inv_eq_one a.val hc

def input (i : Fin k) (g : Fin k → F → ℝ) (n : ℕ) (j : Fin k) (x d : F) :=
  if j = i then bin n 0 else bin n (g j (x + ((j.val:F) - i.val)*d))

def out (i : Fin k) (n : ℕ) (a : Fin k → Fin (n+1)) :=
  ∏ j ∈ univ.erase i, value n (a j)

lemma invariant (i : Fin k) (g : Fin k → F → ℝ) (n : ℕ) (hkp : k ≤ p)
    (j : Fin k) (x d z : F) :
    input i g n j (x+z) (d + -(((j.val:F) - i.val)⁻¹ * z)) = input i g n j x d := by
  by_cases he : j = i
  · simp [input,he]
  · simp only [input, ite_eq_right he]
    rw [mul_add, mul_neg, ← mul_assoc _ _ z, slope hkp he, one_mul]
    congr 2
    abel

lemma target_approx (i : Fin k) (g : Fin k → F → ℝ) (hg : ∀ j, unitBound (g j))
    (hn : 0 < n) (x : F) :
    |complete i g x - target (input i g n) (out i n) x| ≤ k * (1/(n:ℝ)) := by
  rw [IntervalStep.completion_eq, Progression.completion, target, ← expect_sub_distrib]
  rw [← Real.norm_eq_abs]
  apply (RCLike.norm_expect_le (K := ℝ)).trans
  apply expect_le univ_nonempty
  intro d _
  rw [Real.norm_eq_abs]
  let a := fun j : Fin k => input i g n j x d
  let f := fun j : Fin k => g j (x + ((j.val:F) - i.val)*d)
  have hcard : (univ.erase i).card ≤ k := (card_le_card (erase_subset _ _)).trans_eq (by simp)
  apply (diff_prod (univ.erase i) f (fun j => value n (a j))
    (fun j => hg j _) (fun j => value_bounds hn _) (δ := 1/(n:ℝ)) ?_).trans
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
  · intro j hj
    simp only [a, input, ite_eq_right (mem_erase.mp hj).1]
    exact value_error hn (hg j _)

theorem completion_table (hk : 0 < k) (hkp : k ≤ p)
    (i : Fin k) (g : Fin k → F → ℝ) (hg : ∀ j, unitBound (g j))
    (hq : 0 < q) (hn : 0 < n) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hqz : (k:ℝ) * (1/(n:ℝ)) ≤ t)
    (hlen : (k:ℝ) * log (n+1:ℝ) < q * t^2) :
    ∃ P : Table p k (Cell k q → Fin (n+1)),
      (𝔼 x, 𝔼 h, |complete i g x - P.eval x h|) ≤ 5*t := by
  let v := fun (j : Fin k) (z : F) => -(((j.val:F) - i.val)⁻¹*z)
  have hT (a) : 0 ≤ out i n a ∧ out i n a ≤ 1 :=
    ⟨prod_nonneg (fun _ _ => (value_bounds hn _).1),
      prod_le_one₀ (fun _ _ => (value_bounds hn _).1) (fun _ _ => (value_bounds hn _).2)⟩
  have he : 1/(n:ℝ) ≤ t := (le_mul_of_one_le_left (by positivity)
    (show (1:ℝ) ≤ k by exact_mod_cast hk)).trans hqz
  obtain ⟨P,hP⟩ := table_select hk hq (n := n) hn (input i g n) v (invariant i g n hkp)
    (out i n) hT ht ht' he (by simpa using hlen : (k:ℝ) * log (Fintype.card (Fin (n+1))) < q * t^2)
  refine ⟨P,?_⟩
  let O := target (input i g n) (out i n)
  have hh (x h) : |complete i g x - P.eval x h| ≤ t + |O x - P.eval x h| :=
    (abs_sub_le _ (O x) _).trans
      (add_le_add ((target_approx i g hg hn x).trans hqz) le_rfl)
  apply (expect_le_expect (fun x _ => expect_le_expect (fun h _ => hh x h))).trans
  simp only [expect_add_distrib, Fintype.expect_const, O]
  linarith

#print axioms completion_table
end Scales.Double.Grid
