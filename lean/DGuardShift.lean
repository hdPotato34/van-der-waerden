import BohrGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Shift stability of a projected law controls the conditional resampling
operator, including all missing mass on empty fibres. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper LocalAffine CommonIncrements TargetBohr Finset
open scoped Classical BigOperators

variable {G X : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] [Fintype X]
  {μ : X → ℝ} {T : X → G} {d : G}

def Smooth (T : X → G) (μ : X → ℝ) (d : G) :=
  (∑ s, |proj T μ (s+d) - proj T μ s|) ≤ 1/65536

theorem average_bounds (hm : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x ≤ 1)
    (v : X → ℝ) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) :
    0 ≤ avg μ v ∧ avg μ v ≤ 1 := by
  exact ⟨sum_nonneg fun x _ => mul_nonneg (hm _) (hv x).1,
    (sum_le_sum fun x _ => mul_le_of_le_one_right (hm x) (hv x).2).trans h1⟩

theorem shift_average (hμ : Law μ) (hs : Smooth T μ d)
    (v : X → ℝ) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) :
    |avg μ (move (kernel T μ hμ.nn) d v) - avg μ v| ≤ 1/65536 := by
  let P := kernel T μ hμ.nn
  let f := fun s => avg (P.K s) v
  have hf (s) := average_bounds (P.nn s) (P.unit s) v hv
  have h1 : avg μ (move P d v) = ∑ s, proj T μ s * f (s+d) :=
    (proj_sum T μ (fun s => f (s+d))).symm
  have h2 : avg μ v = ∑ s, proj T μ (s+d) * f (s+d) := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight d) (fun s => proj T μ s * f s)).symm
    simp only [f,P,avg,mul_sum,← mul_assoc,weighted]
    conv_rhs => rw [sum_comm]
    simp [ite_mul]
  rw [h1,h2,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine le_trans (sum_le_sum fun s _ => ?_) hs
  rw [← sub_mul,abs_mul,abs_sub_comm,abs_of_nonneg (show 0 ≤ f (s+d) from (hf _).1)]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf _).2

def test (P : Prop) : ℝ := if P then 1 else 0

theorem test_bounds (P : Prop) : 0 ≤ test P ∧ test P ≤ 1 := by
  unfold test
  split <;> norm_num

/-- A high-probability set has two hits with any prescribed smooth separation. -/
theorem two_hits (hμ : Law μ) (hs : Smooth T μ d)
    {P : X → Prop} (hp : 3/4 ≤ avg μ (fun x => test (P x))) :
    ∃ x y, P x ∧ P y ∧ T y = T x + d := by
  let v := fun x => test (P x)
  let K := kernel T μ hμ.nn
  have hm : avg μ v - 1/65536 ≤ avg μ (move K d v) := by
    have h := (abs_le.mp (shift_average hμ hs v fun x => test_bounds _)).1
    change -(1/65536) ≤ avg μ (move K d v) - avg μ v at h
    linarith
  by_contra! h
  have he : avg μ v + avg μ (move K d v) ≤ 1 := by
    unfold avg
    rw [← sum_add_distrib,← hμ.unit]
    apply sum_le_sum
    intro x _
    rw [← mul_add]
    apply mul_le_of_le_one_right (hμ.nn x)
    by_cases hx : P x
    · have hz : move K d v x = 0 := by
        apply sum_eq_zero
        intro y _
        by_cases hy : K.K (T x+d) y = 0
        · rw [hy,zero_mul]
        · have hn : ¬ P y := fun hh => h x y hx hh (K.supp _ _ hy)
          simp [v,test,hn]
      rw [hz]; simp [v,test,hx]
    · rw [show v x = 0 by simp [v,test,hx],zero_add]
      exact (average_bounds (K.nn _) (K.unit _) v fun _ => test_bounds _).2
  change 3/4 ≤ avg μ v at hp
  linarith

end Scales.Double.Guard
