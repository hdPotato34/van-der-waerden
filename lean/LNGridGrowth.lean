import LNGrid

/-! Quantitative double logarithm for the upper edge of each step band. -/
namespace Scales.Convolution.Num
open Real

variable {u k : ℕ}

private theorem shift_four (x : ℝ) (hx : 0 < x) :
    (1-49/x)*(x+4)^12 ≤ x^12-x^11 := by
  have h := shift_power (x/4) (by positivity) 12
  have he : (x-48)*(x+4)^12 ≤ x*x^12 := by
    norm_num at h
    have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤4^13 by norm_num)
    convert h' using 1 <;> ring
  have h' := pow_le_pow_left₀ hx.le (show x ≤ x+4 by linarith) 12
  apply (mul_le_mul_iff_of_pos_left hx).mp
  rw [← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hx.ne']
  linarith

theorem log_log_grid (hu : 65536 ≤ u) :
    ((gridExp u : ℝ)-1)*log 2 ≤ log (log (A (u+1))) := by
  have h1 : 1 ≤ gridExp u := by have := gridExp_large hu; omega
  have he : (2:ℝ)^(gridExp u-1) ≤ log (A (u+1)) := by
    rw [A_next hu,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_pow,Nat.cast_ofNat]
    have hh := mul_le_mul_of_nonneg_left log_two_half
      (show (0:ℝ)≤2^gridExp u by positivity)
    refine le_trans ?_ hh
    have hx : (2:ℝ)^(gridExp u-1)*2=2^gridExp u := by
      rw [← pow_succ, Nat.sub_add_cancel h1]
    linarith
  have hl := log_le_log (by positivity) he
  rw [log_pow, Nat.cast_sub h1, Nat.cast_one] at hl
  exact hl

theorem A_growth (hu : 65536 ≤ u) (hk : 2 ≤ k) (hk' : k ≤ K (u+4)) :
    (1-49/(u:ℝ)) * (sqrt (8/(27*log 2)) * sqrt ((log (k:ℝ))^3)) ≤
      log (log (A (u+1))) := by
  have h : (49:ℝ) ≤ u := by exact_mod_cast (by omega : 49 ≤ u)
  have hu0 : 0 < (u:ℝ) := by positivity
  have hs : 0 ≤ 1-49/(u:ℝ) := sub_nonneg.mpr ((div_le_one hu0).mpr h)
  have hlog := log_scale (u := u+3) hk hk'
  rw [Nat.cast_add,Nat.cast_ofNat,add_assoc,show (3:ℝ)+1=4 by norm_num] at hlog
  have hl := log_two_pos
  refine (mul_le_mul_of_nonneg_left hlog hs).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (shift_four (u:ℝ) hu0)
    (show 0 ≤ 8*log 2 by positivity)).trans ?_
  refine le_trans ?_ (log_log_grid hu)
  rw [show 8*log 2*((u:ℝ)^12-(u:ℝ)^11)=8*((u:ℝ)^12-(u:ℝ)^11)*log 2 by ring]
  apply mul_le_mul_of_nonneg_right _ hl.le
  have h12 := monoPow hu (by decide : 11 ≤ 12)
  rw [gridExp, Nat.cast_sub (by omega : 5*u^11 ≤ 8*u^12)]
  push_cast
  have he : (1:ℝ) ≤ (u:ℝ)^11 := one_le_pow₀ (by linarith)
  linarith

#print axioms A_prime
#print axioms A_growth
end Scales.Convolution.Num
