import LLInterp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Leading coefficients on integer nodes. The product of Lagrange
denominators is a convenient common denominator. -/
noncomputable section
namespace Scales.Convolution.Lift
open Polynomial Finset

variable {k : ℕ}

def slot (i : Fin k) : ℝ := i.val

theorem slot_injective : Function.Injective (slot (k := k)) := by
  intro i j hij
  exact Fin.ext (Nat.cast_injective (R := ℝ) hij)

def den (s : Finset (Fin k)) (i : Fin k) : ℤ :=
  ∏ j ∈ s.erase i, ((i.val : ℤ) - j.val)

theorem cast_den (s : Finset (Fin k)) (i : Fin k) :
    (den s i : ℝ) = lagDen s slot i := by
  simp [den, lagDen, slot, Int.cast_prod]

theorem den_ne (s : Finset (Fin k)) (i : Fin k) : den s i ≠ 0 := by
  intro h
  exact lagDen_ne_zero s slot slot_injective i (by rw [← cast_den, h, Int.cast_zero])

theorem den_lower (s : Finset (Fin k)) (i : Fin k) : 1 ≤ |lagDen s slot i| := by
  rw [← cast_den]
  exact_mod_cast Int.one_le_abs (den_ne s i)

theorem den_upper (s : Finset (Fin k)) (i : Fin k) (hi : i ∈ s) :
    |lagDen s slot i| ≤ (k:ℝ)^(s.card-1) := by
  rw [lagDen, abs_prod, ← card_erase_of_mem hi, ← prod_const]
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro j _
  have hik : (i.val : ℝ) < k := by exact_mod_cast i.isLt
  have hjk : (j.val : ℝ) < k := by exact_mod_cast j.isLt
  unfold slot
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans hik.le,
    (sub_le_self _ (by positivity)).trans hjk.le⟩

def delta (s : Finset (Fin k)) : ℝ := ∏ i ∈ s, lagDen s slot i

theorem delta_ne (s : Finset (Fin k)) : delta s ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => lagDen_ne_zero s slot slot_injective i

theorem delta_bound (s : Finset (Fin k)) :
    |delta s| ≤ (k : ℝ)^((s.card-1)*s.card) := by
  rw [delta, abs_prod, pow_mul, ← prod_const]
  exact prod_le_prod₀ (fun i _ => abs_nonneg _) (den_upper s)

theorem delta_int (s : Finset (Fin k)) (P : ℝ[X]) (hp : P.natDegree < s.card)
    (v : Fin k → ℤ) (hv : ∀ i ∈ s, P.eval (slot i) = v i) :
    ∃ z : ℤ, delta s * P.coeff (s.card-1) = z := by
  refine ⟨∑ i ∈ s, (∏ j ∈ s.erase i, den s j) * v i, ?_⟩
  rw [top_eq_lagSum s slot slot_injective P hp, mul_sum, Int.cast_sum]
  apply sum_congr rfl
  intro i hi
  rw [hv i hi, Int.cast_mul, Int.cast_prod]
  simp_rw [cast_den]
  rw [delta, ← prod_erase_mul _ _ hi, mul_assoc,
    mul_div_cancel₀ _ (lagDen_ne_zero s slot slot_injective i)]

theorem top_small {B H : ℕ} (hB : 0 < B) (s : Finset (Fin k)) (P : ℝ[X])
    (hp : P.natDegree < s.card) (hs : 1 < s.card)
    (hr : ∀ i ∈ s, ∀ j ∈ s, ⌊(B:ℝ)^H * P.eval (slot i)⌋ = ⌊(B:ℝ)^H * P.eval (slot j)⌋) :
    |P.coeff (s.card-1)| ≤ (k:ℝ) / (B:ℝ)^H := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < s.card by omega)
  let Q := P - C (P.eval (slot j))
  have hq : Q.natDegree < s.card :=
    (natDegree_sub_le P (C (P.eval (slot j)))).trans_lt (max_lt hp (by rw [natDegree_C]; omega))
  have he : Q.coeff (s.card-1) = P.coeff (s.card-1) := by
    unfold Q
    rw [coeff_sub, coeff_C_of_ne_zero (by omega), sub_zero]
  rw [← he, top_eq_lagSum s slot slot_injective Q hq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ s, (1:ℝ) / (B:ℝ)^H := by
      apply sum_le_sum
      intro i hi
      rw [abs_div]
      refine (div_le_self (abs_nonneg _) (den_lower s i)).trans ?_
      apply (le_div_iff₀ (by positivity)).mpr
      have ha := (Int.abs_sub_lt_one_of_floor_eq_floor (hr i hi j hj)).le
      rw [← mul_sub, abs_mul, abs_of_pos (show 0 < (B:ℝ)^H by positivity)] at ha
      unfold Q
      rw [mul_comm, eval_sub, eval_C]
      exact ha
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (show s.card ≤ k by simpa using s.card_le_univ)

end Scales.Convolution.Lift
