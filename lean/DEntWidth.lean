import Quiet

/-!
# Width budget for common polynomial flattening

Reserve a factor (n+1)^d in the number of leading coefficients before
starting. This permits every degree descent to use the same exponent
bound even though its list of lower terms is longer.
-/

namespace Scales.Double.Records
open Scales.Upper.Return

def factor (n K : ℕ) := 2 * ((2*n+7) * exponent K (n+1) + 1)
def power (n K d : ℕ) := factor n K ^ (d+1)

variable {n K d q W : ℕ}

theorem power_pos (n K d : ℕ) : 0 < power n K d := by
  unfold power factor
  positivity

theorem exp_mono {a b i j : ℕ} (h : a ≤ b) (h' : i ≤ j) :
    exponent a i ≤ exponent b j :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_left h _)

theorem power_base (n : ℕ) (hq : q+1 ≤ K) :
    exponent (q+1) 1 + 1 ≤ power n K 0 := by
  rw [power, zero_add, pow_one, factor]
  have h := (exp_mono hq (show 1 ≤ n+1 by omega)).trans
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*n+7))
  omega

theorem width (hn : d+1 ≤ n) (hq : q+1 ≤ K) (hw : 8 ≤ W) :
    let U := (W^2)^power n K d
    let R := (2*U)^(d+2)*W^2
    R^exponent (q+1) (d+2)*U ≤ W^power n K (d+1) := by
  intro U R
  have hu : W^2 ≤ U := Nat.le_self_pow (power_pos _ _ _).ne' _
  have hu' : 2 ≤ U := by nlinarith
  have hr : R ≤ U^(2*n+7) := calc
    _ ≤ (U^2)^(d+2)*U :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by rw [sq]; exact Nat.mul_le_mul_right U hu') _) hu
    _ = U^(2*(d+2)+1) := by rw [← pow_mul, pow_succ]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have he := exp_mono hq (show d+2 ≤ n+1 by omega)
  calc
    _ ≤ (U^(2*n+7))^exponent K (n+1)*U := Nat.mul_le_mul_right U
      ((Nat.pow_le_pow_left hr _).trans
        (Nat.pow_le_pow_right (pow_pos (show 0 < U by omega) _) he))
    _ = U^((2*n+7)*exponent K (n+1)+1) := by rw [← pow_mul, pow_succ]
    _ = _ := by
      unfold U power
      rw [← pow_mul, ← pow_mul, pow_succ (factor n K) (d+1)]
      congr 1
      unfold factor
      ring

theorem count_room (hn : d+1 ≤ n) (hq : q*(n+1)^(d+1)+1 ≤ K) :
    (q*(d+1))*(n+1)^d+1 ≤ K := by
  rw [pow_succ' (n+1) d, ← mul_assoc] at hq
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left q (show d+1 ≤ n+1 by omega))) _) hq

end Scales.Double.Records
