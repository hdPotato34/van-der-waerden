import DGuardTuple
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Reindex the mask's sixteen signed slots as two independent octuples. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper Finset
open scoped Classical BigOperators
variable {p : ℕ}
local notation "F" => ZMod p

set_option synthInstance.maxSize 1024
private abbrev Slots (p : ℕ) := (Fin 16 → ZMod p) × (Fin 16 → ZMod p)
private def arrange (v : Slots p) : Eight p × Eight p :=
  let a := fun i => (v.1 i,v.2 i)
  ((((a 0,a 1),(a 2,a 3)),((a 4,a 5),(a 6,a 7))),(((a 8,a 9),(a 10,a 11)),((a 12,a 13),(a 14,a 15))))

private def expand (s : Eight p × Eight p) : Fin 16 → Pt p :=
  ![s.1.1.1.1, s.1.1.1.2, s.1.1.2.1, s.1.1.2.2, s.1.2.1.1, s.1.2.1.2, s.1.2.2.1, s.1.2.2.2, s.2.1.1.1, s.2.1.1.2, s.2.1.2.1, s.2.1.2.2, s.2.2.1.1, s.2.2.1.2, s.2.2.2.1, s.2.2.2.2]

private def perm : Slots p ≃ Eight p × Eight p where
  toFun := arrange
  invFun s := (fun i => (expand s i).1,fun i => (expand s i).2)
  left_inv v := by apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv s := by rfl

private theorem signed (x : Fin 16 → F) :
    Mask.signSum x = (((x 0+x 1)+(x 2+x 3))+((x 4+x 5)+(x 6+x 7))) - (((x 8+x 9)+(x 10+x 11))+((x 12+x 13)+(x 14+x 15))) := by
  unfold Mask.signSum
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change (((Mask.sign 0 : F)*x 0)+(((Mask.sign 1 : F)*x 1)+(((Mask.sign 2 : F)*x 2)+(((Mask.sign 3 : F)*x 3)+(((Mask.sign 4 : F)*x 4)+(((Mask.sign 5 : F)*x 5)+(((Mask.sign 6 : F)*x 6)+(((Mask.sign 7 : F)*x 7)+(((Mask.sign 8 : F)*x 8)+(((Mask.sign 9 : F)*x 9)+(((Mask.sign 10 : F)*x 10)+(((Mask.sign 11 : F)*x 11)+(((Mask.sign 12 : F)*x 12)+(((Mask.sign 13 : F)*x 13)+(((Mask.sign 14 : F)*x 14)+((Mask.sign 15 : F)*x 15)))))))))))))))) = _
  norm_num [Mask.sign]
  ring

private theorem signed_fst (v : Slots p) :
    Mask.signSum v.1 = tx (perm v).1 - tx (perm v).2 := signed _

private theorem signed_snd (v : Slots p) :
    Mask.signSum v.2 = ty (perm v).1 - ty (perm v).2 := signed _

private theorem wt (X : Row p) (v : Slots p) :
    (∏ i, X (v.1 i) (v.2 i)) / (p:ℝ)^16 =
      oct X X (perm v).1 * oct X X (perm v).2 := by
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  change (X (v.1 0) (v.2 0)*(X (v.1 1) (v.2 1)*(X (v.1 2) (v.2 2)*(X (v.1 3) (v.2 3)*(X (v.1 4) (v.2 4)*(X (v.1 5) (v.2 5)*(X (v.1 6) (v.2 6)*(X (v.1 7) (v.2 7)*(X (v.1 8) (v.2 8)*(X (v.1 9) (v.2 9)*(X (v.1 10) (v.2 10)*(X (v.1 11) (v.2 11)*(X (v.1 12) (v.2 12)*(X (v.1 13) (v.2 13)*(X (v.1 14) (v.2 14)*X (v.1 15) (v.2 15)))))))))))))))) / (p:ℝ)^16 =
    (((((X (v.1 0) (v.2 0) / (p:ℝ))*(X (v.1 1) (v.2 1) / (p:ℝ)))*((X (v.1 2) (v.2 2) / (p:ℝ))*(X (v.1 3) (v.2 3) / (p:ℝ))))*(((X (v.1 4) (v.2 4) / (p:ℝ))*(X (v.1 5) (v.2 5) / (p:ℝ)))*((X (v.1 6) (v.2 6) / (p:ℝ))*(X (v.1 7) (v.2 7) / (p:ℝ)))))*((((X (v.1 8) (v.2 8) / (p:ℝ))*(X (v.1 9) (v.2 9) / (p:ℝ)))*((X (v.1 10) (v.2 10) / (p:ℝ))*(X (v.1 11) (v.2 11) / (p:ℝ))))*(((X (v.1 12) (v.2 12) / (p:ℝ))*(X (v.1 13) (v.2 13) / (p:ℝ)))*((X (v.1 14) (v.2 14) / (p:ℝ))*(X (v.1 15) (v.2 15) / (p:ℝ))))))
  ring

variable [Fact p.Prime] {X A : Row p}

private theorem count_exact (X : Row p) (P : F → Prop) [DecidablePred P] :
    (p:ℝ) * (𝔼 x : Fin 16 → F, ∑ r : Fin 16 → F,
      if Mask.signSum x = 0 ∧ P (Mask.signSum r)
        then ∏ i, X (x i) (r i) else 0) =
    p * count X X (fun a b => P (a-b)) := by
  congr 1
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    Nat.cast_pow,← Fintype.sum_prod_type' (fun x r : Fin 16 → F =>
      if Mask.signSum x = 0 ∧ P (Mask.signSum r)
        then ∏ i, X (x i) (r i) else 0),div_eq_mul_inv,sum_mul]
  unfold count
  let : DecidablePred P := fun _ => Classical.propDecidable _
  rw [← Fintype.sum_prod_type' (fun v w : Eight p =>
      if tx v = tx w ∧ P (ty v-ty w) then oct X X v * oct X X w else 0)]
  refine Fintype.sum_equiv perm _ _ fun v => ?_
  simp only [signed_fst,signed_snd,sub_eq_zero,← div_eq_mul_inv]
  by_cases h : tx (perm v).1 = tx (perm v).2 ∧ P (ty (perm v).1 - ty (perm v).2)
  · simp only [h]; exact wt X v
  · simp only [h,ite_false,zero_div]

theorem errors_le (ha : Mask.Row A) (hx : Mask.Row X) (hle : A ≤ X)
    (h : Mask.D8 X ≤ (1/2^100)*Mask.R8 A) :
    errors A X ≤ (1/2^100) * total A X := by
  have he : Mask.D8 X = p * errors X X := by
    simpa only [Mask.D8,errors,ne_eq,sub_eq_zero] using count_exact X (fun a => a ≠ 0)
  have hr : Mask.R8 A ≤ p * total A A := by
    unfold Mask.R8
    rw [count_exact A (fun a => a = 0)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
    by_cases hv : tx v = tx w
    · simp only [hv,and_true,true_and,ite_true]
      split
      · exact le_rfl
      · exact mul_nonneg (oct_nn ha ha _) (oct_nn ha ha _)
    · simp [hv]
  apply (count_mono ha hx hle le_rfl (· ≠ ·)).trans
  apply le_of_mul_le_mul_left _ (prime_pos (p := p))
  change p * errors X X ≤ _
  rw [← he,mul_left_comm]
  exact h.trans (mul_le_mul_of_nonneg_left
    (hr.trans (mul_le_mul_of_nonneg_left (count_mono ha ha le_rfl hle _)
      (Nat.cast_nonneg _))) (by positivity))

end Scales.Double.Guard
