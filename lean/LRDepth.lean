import LRScale

/-! Uniform factors for each of the depth and width estimates. -/
namespace Scales.Convolution.Num
open Real

variable {u j k r : ℕ}

theorem scale_shift (d : ℕ) (hj : 65536 ≤ j) (hju : j ≤ u) :
    (1 - (d:ℝ)/j) * ((u:ℝ)+1)^d ≤ (u:ℝ)^d := by
  have hj' : (0:ℝ) < j := by positivity
  have hju' : (j:ℝ) ≤ u := by exact_mod_cast hju
  have hu' := hj'.trans_le hju'
  have h := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) d) hj' hju'
  refine (mul_le_mul_of_nonneg_right (sub_le_sub_left h 1)
    (by positivity : 0 ≤ ((u:ℝ)+1)^d)).trans ?_
  apply (mul_le_mul_iff_of_pos_left hu').mp
  rw [← mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ hu'.ne']
  exact shift_power _ hu'.le d

theorem loss_nonneg (hj : 65536 ≤ j) {d : ℝ} (hd : d ≤ 65536) : 0 ≤ 1 - d/j := by
  have h : (65536:ℝ) ≤ j := by exact_mod_cast hj
  exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ) < j)).mpr (hd.trans h))

theorem depth_factor (hj : 65536 ≤ j) (hju : j ≤ u) (hlarge : K j ≤ k)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hb : band u k r) :
    (1-4/(j:ℝ)) * optDepth k r ≤ (depth u k:ℝ)+1 := by
  have hn := loss_nonneg hj (by norm_num : (4:ℝ) ≤ 65536)
  have hlog := (log_band hk hr hb).2
  have hs : optDepth k r ≤ 2*((u:ℝ)+1)^4 := by
    refine (min_le_left _ _).trans (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    linarith only [hlog]
  have hd := scale_shift 4 hj hju
  push_cast at hd
  have h1 : (1-4/(j:ℝ)) * optDepth k r ≤ 2*(u:ℝ)^4 :=
    (mul_le_mul_of_nonneg_left hs hn).trans (by linarith only [hd])
  have hK := log_le_log (show (0:ℝ) < K j by exact_mod_cast K_pos _)
    (show (K j:ℝ) ≤ k by exact_mod_cast hlarge)
  rw [K,Nat.cast_pow,Nat.cast_ofNat,log_pow] at hK
  push_cast at hK
  have hK' := (le_div_iff₀ log_two_pos).mpr hK
  have hj0 : (0:ℝ) < j := by positivity
  have hj8 : (j:ℝ) ≤ (j:ℝ)^8 := by exact_mod_cast Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) j
  have h2 : (1-4/(j:ℝ)) * optDepth k r ≤ (Nat.log 2 k:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hn).trans ?_
    have h : (1:ℝ) ≤ 4/j * (log k/log 2) := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hj0).mpr (by linarith only [hK',hj8,hj0])
    linarith only [h,(log_floor hk).2]
  rcases min_choice (2*u^4) (Nat.log 2 k - 1) with h|h
  · unfold depth
    rw [h]
    push_cast
    linarith
  · unfold depth
    rw [h]
    exact h2.trans (by exact_mod_cast (show Nat.log 2 k ≤ Nat.log 2 k - 1 + 1 by omega))

end Scales.Convolution.Num
