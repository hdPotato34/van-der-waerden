import LRBand

/-! Strict support-count inequality for the union over colours. -/
namespace Scales.Convolution.Num
open Real

variable {u t k r d C : ℕ}

theorem support_threshold (hr : 2 ≤ r) (hd : 0 < d) (hdk : 2*d ≤ k)
    (hc : log (C:ℝ) < (k:ℝ)*log r/(2*d)) :
    C*r < r^⌈(k:ℝ)/d⌉₊ := by
  have hr0 : 0 < r := by omega
  by_cases hC : C = 0
  · rw [hC,zero_mul]
    exact pow_pos hr0 _
  have hC0 : 0 < C := Nat.pos_of_ne_zero hC
  have hdR : (0:ℝ) < d := by positivity
  have hl : 0 ≤ log (r:ℝ) := log_natCast_nonneg _
  have h1 : log (r:ℝ) ≤ (k:ℝ)*log r/(2*d) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdk) hl
  have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil ((k:ℝ)/d)) hl
  have h3 : log ((C:ℝ)*r) < log ((r:ℝ)^⌈(k:ℝ)/d⌉₊) := by
    rw [log_mul (by positivity) (by positivity),log_pow]
    refine (add_lt_add_of_lt_of_le hc h1).trans_le (le_trans (le_of_eq ?_) h2)
    field_simp
    ring
  exact_mod_cast (log_lt_log_iff (by positivity) (by positivity)).mp h3

theorem colour_budget (hu : 65536 ≤ u) (hk : 2 ≤ k) (hr : 2 ≤ r) (hband : band u k r)
    (ht : t ≤ 2*u^4) (htk : 2*2^t ≤ k) :
    cost k (m u t) (B u t) (H u t) (w u) t * r < r^⌈(k:ℝ)/(↑(2^t:ℕ))⌉₊ := by
  refine support_threshold hr (by positivity) htk ?_
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact (log_cost hu ht hk (hband.upper hr)).trans_lt (band_margin hu ht hband)

#print axioms colour_budget
end Scales.Convolution.Num
