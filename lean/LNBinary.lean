import LNGrowth
import Mathlib.Analysis.Real.Sqrt

/-! The binary constant for any k covered by the upper end of the band. -/
namespace Scales.Convolution.Num
open Real

theorem shift_power (x : ℝ) (hx : 0 ≤ x) (d : ℕ) :
    (x-(d:ℝ))*(x+1)^d ≤ x*x^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ, pow_succ, pow_succ, mul_comm ((x+1)^d), ← mul_assoc]
    have h : (x-((d:ℝ)+1))*(x+1) ≤ (x-(d:ℝ))*x := by linarith
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (x+1)^d)).trans ?_
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right ih hx).trans (le_of_eq (by ring))

private theorem shift_twelve (x : ℝ) (hx : 0 < x) :
    (1-13/x)*(x+1)^12 ≤ x^12-x^11 := by
  have h := shift_power x hx.le 12
  norm_num at h
  have h' := pow_le_pow_left₀ hx.le (show x ≤ x+1 by linarith) 12
  apply (mul_le_mul_iff_of_pos_left hx).mp
  rw [← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hx.ne']
  linarith

theorem log_two_pos : (0:ℝ) < log 2 := lt_of_lt_of_le (by norm_num) log_two_half

theorem log_scale {u k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ K (u+1)) :
    sqrt (8 / (27 * log 2)) * sqrt ((log (k:ℝ))^3) ≤
      8 * log 2 * ((u:ℝ)+1)^12 := by
  have hl := log_le_log (show 0 < (k:ℝ) by positivity)
    (show (k:ℝ) ≤ K (u+1) by exact_mod_cast hk')
  rw [K,Nat.cast_pow,Nat.cast_ofNat,log_pow] at hl
  push_cast at hl
  have h := log_two_pos
  rw [← sqrt_mul (by positivity)]
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg _) hl 3)
    (by positivity : 0 ≤ 8/(27*log 2))).trans ?_
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<27*log 2)).mpr
  exact le_of_eq (by ring)

theorem binary_bound {u k : ℕ} (hu : 65536 ≤ u) (hk : 2 ≤ k) (hk' : k ≤ K (u+1)) :
    (1-13/(u:ℝ)) * (sqrt (8/(27*log 2)) * sqrt ((log (k:ℝ))^3)) ≤
      log 2 * ((↑(2*u^4:ℕ):ℝ)+1) *
        (6*(u:ℝ)^8 - (↑(2*u^4:ℕ):ℝ)^2/2 - 2*(u:ℝ)^7) := by
  have h : (13:ℝ) ≤ u := by exact_mod_cast (by omega : 13 ≤ u)
  have hu0 : 0 < (u:ℝ) := by positivity
  have hs : 0 ≤ 1-13/(u:ℝ) := sub_nonneg.mpr ((div_le_one hu0).mpr h)
  have hl := log_two_pos
  have h1 := shift_twelve (u:ℝ) hu0
  refine (mul_le_mul_of_nonneg_left (log_scale hk hk') hs).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8*log 2)).trans ?_
  push_cast
  have h2 : (u:ℝ)^7 ≤ (u:ℝ)^8 := pow_le_pow_right₀ (by linarith) (by decide)
  have h3 : 8*((u:ℝ)^12-(u:ℝ)^11) ≤
      (2*(u:ℝ)^4+1)*(6*(u:ℝ)^8 - (2*(u:ℝ)^4)^2/2 - 2*(u:ℝ)^7) := by
    linarith only [h2, show (0:ℝ) ≤ (u:ℝ)^11 by positivity,
      show (0:ℝ) ≤ (u:ℝ)^8 by positivity]
  rw [mul_comm (8:ℝ), mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 hl.le

theorem binary_growth {u k p : ℕ} (hu : 65536 ≤ u) (hk : 2 ≤ k) (hk' : k ≤ K (u+1))
    (hp : Q u (2*u^4) ^ (b u (2*u^4) ^ n u) ≤ 2*p) :
    (1-13/(u:ℝ)) * (sqrt (8/(27*log 2)) * sqrt ((log (k:ℝ))^3)) ≤
      log (log (p:ℝ)) :=
  (binary_bound hu hk hk').trans (growth hu le_rfl hp)

#print axioms binary_growth
end Scales.Convolution.Num
