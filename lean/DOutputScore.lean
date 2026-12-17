import DOutputRound
import DGridCompletion

/-! Apply the signed score bound to the output bins. -/
noncomputable section
namespace Scales.Double.Order
open Scales.Upper Scales.Upper.CubeDefs Real Finset
open scoped BigOperators Classical

open Completion

variable {p k n C m q : ℕ} {A : Type} {B M H L ξ : ℝ}
local notation "F" => ZMod p

def post (P : Table p k A) (f : ℝ → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    Table p k A :=
  { P with test := fun l r => f (P.test l r), unit := fun _ _ => hf _ }

def scale (w : ℝ → ℝ) (U y : ℝ) := min 1 (max 0 (w y / U))

lemma scale_unit (w : ℝ → ℝ) (U y : ℝ) : 0 ≤ scale w U y ∧ scale w U y ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma post_bound (j : Fin m) {a x y : ℝ} (ha : |a| ≤ 1) (w : ℝ → ℝ)
    {U : ℝ} (hU : 0 < U) (hw : 0 ≤ w (Round.read j x) ∧ w (Round.read j x) ≤ U) :
    a * w (Round.read j x) ≤
      U * (a * scale w U (Round.read j y) + Round.costAt j x y) := by
  by_cases he : Round.slot j x = Round.slot j y
  · have eq : Round.read j x = Round.read j y := by simp [Round.read,he]
    rw [← eq,scale,max_eq_right (div_nonneg hw.1 hU.le),
      min_eq_right ((div_le_one hU).mpr hw.2), Round.costAt, ite_eq_left he]
    field_simp
    linarith
  · rw [Round.costAt,ite_eq_right he]
    have ht : |w (Round.read j x) - U*scale w U (Round.read j y)| ≤ U := by
      have h1 := scale_unit w U (Round.read j y)
      exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    have hab := mul_le_mul ha ht (abs_nonneg _) zero_le_one
    rw [← abs_mul,one_mul] at hab
    linarith only [le_of_abs_le hab]

variable [Fact p.Prime]

theorem post_estimate (P : Table p k A) {a : F → ℝ} (ha : ∀ x, |a x| ≤ 1)
    (hm : 0 < m) (T : F → ℝ) (hT : unitBound T)
    (herr : (𝔼 x, 𝔼 h, |T x - P.eval x h|) ≤ 5*(1/(m:ℝ)^2))
    (hr : 16/(m:ℝ) ≤ ξ)
    (hs : ∀ Q : Table p k A, Q.score a ≤ 1/(m:ℝ)) :
    ∃ V : F → ℝ, unitBound V ∧ avg (fun t => |T t - V t|) ≤ ξ ∧
      ∀ (U : ℝ) (w : ℝ → ℝ), (∀ t, 0 ≤ w (V t) ∧ w (V t) ≤ U) →
        avg (fun t => (2*a t) * w (V t)) ≤ U * ξ := by
  obtain ⟨j,hj⟩ := Round.choose hm T P.eval (fun x => (hT x).1)
    (fun x h => (P.eval_bounds x h).1) herr
  let V := fun t => Round.read j (T t)
  have avg_e (f : F → ℝ) : avg f = 𝔼 x, f x := by
    rw [Fintype.expect_eq_sum_div_card,avg,← mul_sum,mass,div_eq_inv_mul]
  refine ⟨V,fun t => Round.unit j (hT t),?_,?_⟩
  · rw [avg_e]
    apply le_trans _ hr
    apply expect_le univ_nonempty
    intro x _
    exact (Round.near j (hT x).1).trans (by gcongr; norm_num)
  · intro U w hw
    have hU0 := (hw 0).1.trans (hw 0).2
    rcases hU0.eq_or_lt with h|hU
    · subst U
      have hzero (x) := (hw x).2.antisymm (hw x).1
      simp [hzero,avg]
    let Q := post P (fun x => scale w U (Round.read j x))
      (fun _ => scale_unit _ _ _)
    have he (x : F) (h : Fin k → F) : 2*a x * w (V x) ≤
        2*U * (a x * Q.eval x h + Round.costAt j (T x) (P.eval x h)) := by
      rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (post_bound j (ha x) w hU (hw x)) (by norm_num : (0:ℝ) ≤ 2)
    have hs' := hs Q
    rw [Table.score,expect_comm] at hs'
    rw [avg_e]
    have hp := expect_le_expect (s:=univ) (fun x _ => expect_le_expect (s:=univ) (fun h _ => he x h))
    simp only [Fintype.expect_const,← mul_expect,expect_add_distrib] at hp
    apply hp.trans
    simp only [← mul_expect] at hs'
    have hh := mul_le_mul_of_nonneg_left (add_le_add hs' hj) (by positivity : 0 ≤ 2*U)
    apply hh.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hr hU.le)
    field_simp
    linarith

#print axioms post_estimate

def signedRoot (D I : F → ℝ) (c : ℝ) (x : F) := (D x - c * I x)/2

omit [Fact p.Prime] in
lemma root_unit {D I : F → ℝ} {c : ℝ} (hD : unitBound D) (hI : unitBound I)
    (hc : 0 ≤ c) (hc' : c ≤ 2) (x : F) : |signedRoot D I c x| ≤ 1 := by
  have h0 := mul_nonneg hc (hI x).1
  have h1 := mul_le_of_le_one_right hc (hI x).2
  unfold signedRoot
  exact abs_le.mpr ⟨by linarith [(hD x).1], by linarith [(hD x).2]⟩

theorem approximate (hs : Spectral C) (hk : 0 < k) (hkp : k ≤ p)
    (hm : 0 < m) (hr : 16/(m:ℝ) ≤ ξ) (hq : 0 < q) (hn : 0 < n)
    (hqz : (k:ℝ) * (1/(n:ℝ)) ≤ 1/(m:ℝ)^2)
    (hlen : (k:ℝ) * log (n+1:ℝ) < q * (1/(m:ℝ)^2)^2)
    (hB : 100 ≤ B) (hA : overhead k ≤ B)
    (hmB : (m:ℝ) ≤ B) (hM : B^(k+2) ≤ M)
    (hc : log (Fintype.card (Grid.Cell k q → Fin (n+1))) ≤ B)
    (hH : cost C k M ≤ H) (hL : 1 ≤ L)
    (hp : H^(2*k)*(4*M+log L) ≤ log p)
    {D I : F → ℝ} {c : ℝ} (hD : unitBound D) (hI : unitBound I)
    (hc0 : 0 ≤ c) (hc' : c ≤ 2) (hcap : Capped (signedRoot D I c) L) :
    Approx k D I c ξ := by
  intro i g hg
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨P,hP⟩ := Grid.completion_table hk hkp i g hg hq hn
    (by positivity) (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ h1) |>.trans (by norm_num) : 1/(m:ℝ)^2 ≤ 1) hqz hlen
  have hr0 := root_unit hD hI hc0 hc'
  have hQ (Q : Table p k (Grid.Cell k q → Fin (n+1))) :
      Q.score (signedRoot D I c) ≤ 1/(m:ℝ) := by
    have h := score_tiny hs Q hr0 hcap hB hA (by linarith : 1 ≤ B)
      (by rw [← pow_succ']; exact hM) hc hH hL hp
    exact h.le.trans (one_div_le_one_div_of_le (by positivity) hmB)
  obtain ⟨V,hV,herr,hu⟩ := post_estimate P hr0 hm (complete i g)
    (complete_unit i g (fun a _ => hg a)) hP hr hQ
  refine ⟨V,hV,herr,fun U w hw => ?_⟩
  have h (x : F) : 2 * signedRoot D I c x = D x - c * I x := by unfold signedRoot; ring
  simpa only [h] using hu U w hw

#print axioms approximate

end Scales.Double.Order
