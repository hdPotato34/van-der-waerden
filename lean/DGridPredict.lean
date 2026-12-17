import CubeDefs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Choosing a cell by exponential weights

If the vector of targets is a convex combination of a finite set of
vectors then, at some coordinate, the target can be predicted from
the rounded values at the other coordinates. This is a direct finite
version of the information argument in the paper.
-/
noncomputable section
namespace Scales.Double.Grid
open Real Finset
open scoped BigOperators Classical

variable {A : Type} [Fintype A] [Nonempty A]

def prediction (w f : A → ℝ) :=
  (∑ a, rexp (w a) * f a) / (∑ a, rexp (w a))

private theorem sum_pos_exp (w : A → ℝ) : 0 < ∑ a, rexp (w a) :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem range_prediction (w f : A → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ prediction w f ∧ prediction w f ≤ 1 := by
  unfold prediction
  have h := sum_pos_exp w
  constructor
  · exact div_nonneg (sum_nonneg (fun i _ => mul_nonneg (exp_pos _).le (hf i).1)) h.le
  · rw [div_le_iff₀ h, one_mul]
    exact sum_le_sum fun a _ => mul_le_of_le_one_right (exp_pos _).le (hf a).2

def learn (w f : A → ℝ) (t y : ℝ) (a : A) :=
  w a + (if prediction w f ≤ y then t else -t) * (f a - prediction w f) - t^2

theorem exp_le (w f : A → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (y : ℝ) :
    (∑ a, rexp (learn w f t y a)) ≤ ∑ a, rexp (w a) := by
  let b := prediction w f
  let g := if b ≤ y then t else -t
  have hb : 0 ≤ b ∧ b ≤ 1 := range_prediction w f hf
  have hg : |g| = t := by
    dsimp [g]
    split <;> simp [abs_of_nonneg ht]
  have hmean : ∑ a, rexp (w a) * (f a - b) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    dsimp [b, prediction]
    rw [mul_div_cancel₀ _ (sum_pos_exp w).ne', sub_self]
  have he (a : A) : rexp (g * (f a - b)) ≤ 1 + g * (f a - b) + t^2 := by
    have h₀ : |g * (f a - b)| ≤ t := by
      rw [abs_mul, hg]
      exact mul_le_of_le_one_right ht (abs_le.mpr (by constructor <;> linarith [hf a]))
    have hh := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (h₀.trans ht'))
    have hs := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
    rw [sq_abs] at hs
    linarith
  calc
    _ = (∑ a, rexp (w a) * rexp (g * (f a - b))) / rexp (t^2) := by
      simp only [learn, exp_sub, exp_add, div_eq_mul_inv, sum_mul, b, g]
    _ ≤ (∑ a, rexp (w a) * (1 + g * (f a - b) + t^2)) / rexp (t^2) := by
      gcongr with a
      exact he a
    _ = (∑ a, rexp (w a)) * (t^2 + 1) / rexp (t^2) := by
      congr 1
      simp only [mul_add, mul_one, sum_add_distrib, mul_left_comm (rexp _) g,
        ← mul_sum, hmean, mul_zero, add_zero, ← sum_mul]
      ring
    _ ≤ _ := by
      apply (div_le_iff₀ (exp_pos _)).mpr
      exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (sum_pos_exp w).le

variable {U : Type} [Fintype U] [Nonempty U]

omit [Nonempty A] in
theorem learn_gain (w f : A → ℝ) (L : U → A) {t z y : ℝ}
    (ht : 0 ≤ t) (hy : |z - y| ≤ t) (h : (𝔼 u, f (L u)) = z) :
    (𝔼 u, w (L u)) + t * (|z - prediction w f| - 3*t) ≤
      𝔼 u, learn w f t y (L u) := by
  simp only [learn, expect_sub_distrib, expect_add_distrib, ← mul_expect, h, Fintype.expect_const]
  have ha := (abs_le.mp hy)
  split <;> rename_i hc
  · rcases le_total z (prediction w f) with h₀ | h₀
    · rw [abs_of_nonpos (sub_nonpos.mpr h₀)]
      nlinarith [mul_le_mul_of_nonneg_left (show prediction w f ≤ t + z by linarith) ht]
    · rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
      linarith [sq_nonneg t]
  · rcases le_total z (prediction w f) with h₀ | h₀
    · rw [abs_of_nonpos (sub_nonpos.mpr h₀)]
      linarith [sq_nonneg t]
    · rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
      nlinarith [mul_le_mul_of_nonneg_left (show z ≤ t + prediction w f by linarith) ht]

variable {I X B : Type} [Fintype I] [Fintype X] [Nonempty X]

/-- Predict one entry using only other rounded entries. -/
theorem predict (f : I → A → ℝ) (hf : ∀ i a, 0 ≤ f i a ∧ f i a ≤ 1)
    (L : X → U → A) (z : I → X → ℝ)
    (hz : ∀ i x, (𝔼 u, f i (L x u)) = z i x)
    (label : I → X → B) (decode : B → ℝ) {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hlabel : ∀ i x, |z i x - decode (label i x)| ≤ t)
    (hlen : log (Fintype.card A) < Fintype.card I * t^2) :
    ∃ (i : I) (D : X → ℝ), (∀ x, 0 ≤ D x ∧ D x ≤ 1) ∧
      (∀ x y, (∀ j, j ≠ i → label j x = label j y) → D x = D y) ∧
      (𝔼 x, |z i x - D x|) ≤ 4*t := by
  by_contra hno
  have step (i : I) (D : X → ℝ) (hd : ∀ x, 0 ≤ D x ∧ D x ≤ 1)
      (he : ∀ x y, (∀ j, j ≠ i → label j x = label j y) → D x = D y) :
      4*t ≤ 𝔼 x, |z i x - D x| :=
    le_of_not_ge fun h => hno ⟨i,D,hd,he,h⟩
  have grow (S : Finset I) : ∃ w : X → A → ℝ,
      (∀ x y, (∀ j ∈ S, label j x = label j y) → w x = w y) ∧
      (∀ x, ∑ a, rexp (w x a) ≤ Fintype.card A) ∧
      S.card * t^2 ≤ 𝔼 x, 𝔼 u, w x (L x u) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ _ => 0, fun _ _ _ => rfl, ?_, ?_⟩ <;> simp
    | @insert i S hi ih =>
      obtain ⟨w,hw,hcap,hgain⟩ := ih
      let D := fun x => prediction (w x) (f i)
      have hD := step i D (fun x => range_prediction (w x) _ (hf i)) (by
        intro x y h
        dsimp only [D]
        rw [hw x y (fun j hj => h j (by rintro rfl; exact hi hj))])
      refine ⟨fun x => learn (w x) (f i) t (decode (label i x)), ?_, ?_, ?_⟩
      · intro x y h
        dsimp only
        rw [hw x y (fun j hj => h j (mem_insert_of_mem hj)), h i (mem_insert_self _ _)]
      · exact fun x => (exp_le (w x) _ (hf i) ht.le ht' _).trans (hcap x)
      · have hg := expect_le_expect (s := (univ : Finset X)) (fun x _ =>
          learn_gain (w x) (f i) (L x) ht.le (hlabel i x) (hz i x))
        rw [expect_add_distrib, ← mul_expect, expect_sub_distrib, Fintype.expect_const] at hg
        rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        apply le_trans _ hg
        dsimp only [D] at hD
        linarith [mul_le_mul_of_nonneg_left hD ht.le]
  obtain ⟨w,_,hcap,hgain⟩ := grow univ
  rw [card_univ] at hgain
  apply hlen.not_ge
  refine hgain.trans (expect_le univ_nonempty (fun x _ =>
    expect_le univ_nonempty (fun u _ => ?_)))
  have hb := (single_le_sum (f := fun a => rexp (w x a))
    (fun a _ => (exp_pos _).le) (mem_univ (L x u))).trans (hcap x)
  exact (log_exp (w x (L x u))).symm.le.trans (log_le_log (exp_pos _) hb)

#print axioms predict
end Scales.Double.Grid
