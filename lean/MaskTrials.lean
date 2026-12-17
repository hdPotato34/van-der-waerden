import MaskRelations

/-! The same independent trials are applied to every row, with one
weight per slot even when a point occurs more than once. -/
noncomputable section
namespace Scales.Upper.Mask
open Finset
open scoped BigOperators Classical
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

def applyMask (V W : F → F → ℝ) (x r : F) := V x r * W x r

theorem Row.multiply {V W : F → F → ℝ} (hV : Row V)
    (hW : ∀ x r, 0 ≤ W x r ∧ W x r ≤ 1) : Row (applyMask V W) := by
  constructor
  · exact fun x r => mul_nonneg (hV.1 x r) (hW x r).1
  · intro x
    exact (sum_le_sum fun r _ =>
      mul_le_of_le_one_right (hV.1 x r) (hW x r).2).trans (hV.2 x)

private theorem prob_bounds (x r : Fin 16 → F) : 0 ≤ prob x r ∧ prob x r ≤ 1 :=
  ⟨expect_nonneg fun _ _ => prod_nonneg fun _ _ => (factor_bounds _ _ _).1,
    expect_le univ_nonempty fun _ _ => prod_le_one₀
      (fun _ _ => (factor_bounds _ _ _).1) fun _ _ => (factor_bounds _ _ _).2⟩

private theorem tuple_avg (V : F → F → ℝ) (x r : Fin 16 → F) (u : ℕ) :
    (𝔼 s : Fin u → F × F, ∏ i, applyMask V (mask s) (x i) (r i)) =
      prob x r ^ u * ∏ i, V (x i) (r i) := by
  rw [prob, Finset.expect_pow, Fintype.piFinset_univ, expect_mul]
  apply expect_congr rfl
  intro s _
  simp only [applyMask, mask, prod_mul_distrib]
  rw [mul_comm, prod_comm]

private theorem weighted_avg (V : F → F → ℝ) (u : ℕ)
    (Q : (Fin 16 → F) → (Fin 16 → F) → Prop) [∀ x, DecidablePred (Q x)] :
    (𝔼 s : Fin u → F × F, (p:ℝ) * 𝔼 x, ∑ r,
      if Q x r then ∏ i, applyMask V (mask s) (x i) (r i) else 0) =
    (p:ℝ) * 𝔼 x, ∑ r, if Q x r then prob x r ^ u * ∏ i, V (x i) (r i) else 0 := by
  rw [← mul_expect, expect_comm]
  congr 1
  apply expect_congr rfl
  intro x _
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro r _
  by_cases h : Q x r
  · simp only [h, ite_true, tuple_avg]
  · simp only [h, ite_false, Fintype.expect_const]

theorem good_avg {V : F → F → ℝ} (hV : Row V) (u : ℕ) :
    ((3/2) * base)^u * R8 V ≤
      𝔼 s : Fin u → F × F, R8 (applyMask V (mask s)) := by
  unfold R8
  rw [weighted_avg V u (fun x r => signSum x = 0 ∧ signSum r = 0), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_expect]
  apply expect_le_expect
  intro x _
  rw [mul_sum]
  apply sum_le_sum
  intro r _
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by unfold base; positivity) (prob_good h.1 h.2) _)
      (prod_nonneg fun _ _ => hV.1 _ _)
  · rw [mul_zero]

private theorem bad_point {V : F → F → ℝ} (hp : 16 < p) (hV : Row V)
    (u : ℕ) (x : Fin 16 → F) :
    (∑ r, if signSum x = 0 ∧ signSum r ≠ 0 then
      prob x r^u * ∏ i, V (x i) (r i) else 0) ≤
      base^u * (∑ r : Fin 16 → F, if signSum x = 0 ∧ signSum r ≠ 0
        then ∏ i, V (x i) (r i) else 0) + exception x := by
  by_cases hx : signSum x = 0
  swap
  · simp [hx, exception]
  by_cases hg : generic x
  · simp only [exception, hg, not_true_eq_false, and_false, ite_false, add_zero, mul_sum]
    apply sum_le_sum
    intro r _
    split
    · rename_i h
      rw [prob_bad hp hg h.2]
    · simp
  simp only [exception, hx, hg, not_false_eq_true, and_self, ite_true]
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg
    (pow_nonneg (by unfold base; positivity) _) (sum_nonneg fun r _ => by
      split
      · exact prod_nonneg fun _ _ => hV.1 _ _
      · exact le_rfl)))
  calc
    _ ≤ ∑ r : Fin 16 → F, ∏ i, V (x i) (r i) := by
      apply sum_le_sum
      intro r _
      have h0 : 0 ≤ ∏ i, V (x i) (r i) := prod_nonneg fun _ _ => hV.1 _ _
      split
      · exact mul_le_of_le_one_left h0 (pow_le_one₀ (prob_bounds _ _).1 (prob_bounds _ _).2)
      · exact h0
    _ = ∏ i, ∑ r, V (x i) r := (Fintype.prod_sum _).symm
    _ ≤ 1 := prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => hV.1 _ _) fun _ _ => hV.2 _

theorem bad_avg {V : F → F → ℝ} (hp : 16 < p) (hV : Row V) (u : ℕ) :
    (𝔼 s : Fin u → F × F, D8 (applyMask V (mask s))) ≤ base^u + 32^16/(p:ℝ) := by
  unfold D8
  rw [weighted_avg V u (fun x r => signSum x = 0 ∧ signSum r ≠ 0)]
  apply (mul_le_mul_of_nonneg_left
    (expect_le_expect fun x _ => bad_point hp hV u x) (by positivity : (0:ℝ) ≤ p)).trans
  rw [expect_add_distrib, ← mul_expect, mul_add, mul_left_comm]
  exact add_le_add (mul_le_of_le_one_right (by unfold base; positivity) (D8_le_one hV))
    (exception_bound p)

#print axioms good_avg
#print axioms bad_avg

end Scales.Upper.Mask
