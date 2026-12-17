import LHGrid
import LHDigits

/-! The full convolution has a positive evaluation at every chosen slot. -/
noncomputable section
namespace Scales.Convolution.Hankel
open Finset
open scoped Classical

variable {n N D B G j h : ℕ} [NeZero N]

theorem kernel_value (hN : 5*D ≤ N) (p i k : Grid n D) :
    (kernel n N D B j G h (slot N p - embed N i - embed N k) : ℝ) =
      (B:ℝ)^(G*h*D^j) * ∑ r : Grid n D,
        mon (nodes n D B j G) r p * mon (nodes n D B j G) r i *
          mon (nodes n D B j G) r k := by
  rw [kernel, ite_eq_left (fun v => (slot_val hN p i k v).2)]
  push_cast
  congr 1
  apply sum_congr rfl
  intro r _
  unfold mon
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro v _
  rw [(slot_val hN p i k v).1, pow_add, pow_add]
  rfl

theorem form_value (hN : 5*D ≤ N) (z : Ambient n N → ℝ)
    (hs : ∀ x, ¬ (∀ v, (x v).val < D) → z x = 0)
    (p : Grid n D) :
    quad (kernel n N D B j G h) z (slot N p) =
      (B:ℝ)^(G*h*D^j) * ∑ r : Grid n D,
        mon (nodes n D B j G) r p * (value (nodes n D B j G) (z ∘ embed N) r)^2 := by
  have hDN : D ≤ N := by omega
  rw [quad, star_grid hDN _ _ hs]
  simp only [star_grid hDN _ _ hs, kernel_value hN, value, sq, sum_mul, mul_sum,
    Function.comp_apply]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

theorem form_bounds (hN : 5*D ≤ N) (hd : 2 ≤ D) (hB : D+2 ≤ B)
    (hb : 2*n*D*D ≤ B) (hG : 0 < G) (z : Ambient n N → ℝ)
    (hs : ∀ x, ¬ (∀ v, (x v).val < D) → z x = 0)
    (p : Grid n D) (q : ℕ) (hq : ∑ v, weight D j v * (p v).val = q) :
    let F := quad (kernel n N D B j G h) z (slot N p)
    let F₀ := energy (D := D) B j G (z ∘ embed N) * (B:ℝ)^(G*(h*D^j+q))
    F₀ ≤ F ∧ F ≤ F₀ * 2 := by
  dsimp only
  rw [form_value hN z hs, energy, sum_mul, sum_mul, mul_sum]
  simp only [Nat.mul_add, ← Nat.mul_assoc, pow_add]
  constructor
  · apply sum_le_sum
    intro r _
    have he := mon_bounds hd hB hb (j := j) hG p r q hq
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right he.1 (sq_nonneg _)) (by positivity))
    exact le_of_eq (by ring)
  · apply sum_le_sum
    intro r _
    have he := mon_bounds hd hB hb (j := j) hG p r q hq
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right he.2 (sq_nonneg _)) (by positivity)) ?_
    exact le_of_eq (by ring)

end Scales.Convolution.Hankel
