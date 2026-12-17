import DGuardTuple

/-! A deterministic prediction of the left ordinate sum from the left
abscissa sum. Choosing the best predictor directly on the left avoids
an extra loss in the error estimate. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper TargetBohr Finset
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {A X : Row p}
local notation "F" => ZMod p

def integral (A X : Row p) (f : Eight p → ℝ) :=
  ∑ v, oct A X v * proj tx (oct X X) (tx v) * f v

def loss (A X : Row p) (z r : F) :=
  ∑ v, if tx v = z ∧ ty v ≠ r then oct A X v else 0

theorem predict (hx : Mask.Row X) (A : Row p) :
    ∃ φ : F → F, total A X - errors A X ≤
      integral A X (fun v => test (ty v = φ (tx v))) := by
  choose φ _ hφ using fun z => exists_min_image univ (loss A X z) univ_nonempty
  refine ⟨φ,sub_le_iff_le_add'.mpr ?_⟩
  have he : errors A X = ∑ w, loss A X (tx w) (ty w) * oct X X w := by
    unfold errors count loss
    rw [sum_comm]
    simp only [sum_mul,ite_mul,zero_mul]
    refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
    by_cases h : tx v = tx w ∧ ty v ≠ ty w <;> simp only [h,ite_false]
  rw [he]
  apply le_trans _ (add_le_add_left (sum_le_sum (s := univ) (fun w _ =>
    mul_le_mul_of_nonneg_right (hφ (tx w) (ty w) (mem_univ _)) (oct_nn hx hx w))) _)
  rw [total_proj,integral]
  unfold loss
  simp only [sum_mul]
  rw [sum_comm (f := fun w v =>
    (if tx v = tx w ∧ ty v ≠ φ (tx w) then oct A X v else 0) * oct X X w)]
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  simp only [proj,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  by_cases hz : tx v = tx w
  · by_cases hr : ty v = φ (tx w) <;> simp [hz,hr,test]
  · simp [hz,Ne.symm hz]

end Scales.Double.Guard
