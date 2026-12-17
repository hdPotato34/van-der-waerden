import LRDepth

/-! Absorb the integer rounding and the width reserve at every truncation depth. -/
namespace Scales.Convolution.Num
open Real
variable {u j k r : ℕ}

theorem width_factor (hj : 65536 ≤ j) (hju : j ≤ u)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hb : band u k r) :
    (1-32/(j:ℝ)) * (logArea k r - optDepth k r ^ 2 / 2) ≤
      6*(u:ℝ)^8 - (depth u k:ℝ)^2/2 - 2*(u:ℝ)^7 := by
  obtain ⟨hl,hr'⟩ := log_band hk hr hb
  obtain ⟨he,hs⟩ := depth_square_error (hj.trans hju) hk hr hb
  have hd := scale_shift 8 hj hju
  push_cast at hd
  have h1 : (1-8/(j:ℝ))*logArea k r ≤ 6*(u:ℝ)^8 :=
    (mul_le_mul_of_nonneg_left hr' (loss_nonneg hj (by norm_num))).trans (by linarith only [hd])
  have hj0 : (0:ℝ) < j := by positivity
  have h7 : (1:ℝ) ≤ (u:ℝ)^7 := by exact_mod_cast upow (hj.trans hju) 7
  have h8 : (1:ℝ) ≤ (u:ℝ)^8 := by exact_mod_cast upow (hj.trans hju) 8
  have hju' : (j:ℝ) ≤ u := by exact_mod_cast hju
  have h2 : 3*(u:ℝ)^7 ≤ logArea k r/j := by
    rw [le_div_iff₀ hj0]
    linarith only [hl,h8,mul_le_mul_of_nonneg_left hju' (by positivity : 0 ≤ (u:ℝ)^7)]
  have h3 := mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr hj0.le)
  simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
  linarith only [h1,h2,h3,he,h7]

theorem uniform_factor (hj : 65536 ≤ j) (hju : j ≤ u) (hlarge : K j ≤ k)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hb : band u k r) :
    (1-36/(j:ℝ)) * log 2 * optDepth k r * (logArea k r - optDepth k r ^ 2 / 2) ≤
      log 2 * ((depth u k:ℝ)+1) * (6*(u:ℝ)^8 - (depth u k:ℝ)^2/2 - 2*(u:ℝ)^7) := by
  have h1 := depth_factor hj hju hlarge hk hr hb
  have h2 := width_factor hj hju hk hr hb
  have hs : 0 ≤ optDepth k r := le_min (sqrt_nonneg _)
    (div_nonneg (log_natCast_nonneg _) log_two_pos.le)
  have hw : 0 ≤ logArea k r - optDepth k r ^ 2 / 2 := by
    linarith only [(depth_square_error (hj.trans hju) hk hr hb).2,sq_nonneg (optDepth k r)]
  have h3 : 1-36/(j:ℝ) ≤ (1-4/(j:ℝ))*(1-32/(j:ℝ)) := by
    simp only [div_eq_mul_inv]
    linarith only [sq_nonneg ((j:ℝ)⁻¹)]
  have h4 := mul_le_mul h1 h2
    (mul_nonneg (loss_nonneg hj (by norm_num)) hw) (by positivity)
  have h5 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hs hw)
  have hl := log_two_pos
  linarith only [mul_le_mul_of_nonneg_left h5 hl.le,mul_le_mul_of_nonneg_left h4 hl.le]

#print axioms uniform_factor
end Scales.Convolution.Num
