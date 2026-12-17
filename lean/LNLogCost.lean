import LNBudget

/-! Actual logarithmic cost for finite intervals and at arbitrary longer test lengths. -/
namespace Scales.Convolution.Num
open Real

variable {u t k : ℕ}

theorem log_cost_eq (u t k : ℕ) :
    log (cost k (m u t) (B u t) (H u t) (w u) t) =
      (countExp u t : ℝ) * log (↑(k + v u t + 2 + B u t^H u t:ℕ) : ℝ) := by
  unfold cost
  dsimp only
  rw [Nat.cast_pow, log_pow]
  rfl

theorem budget_real (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) :
    (countExp u t : ℝ) * (2:ℝ)^(64*u^6) ≤ 2^E u := by
  exact_mod_cast power_budget hu ht

theorem log_cost (hu : 65536 ≤ u) (ht : t ≤ 2*u^4)
    (_hk : 2 ≤ k) (hk' : k ≤ K (u+1)) :
    log (cost k (m u t) (B u t) (H u t) (w u) t) ≤ (2:ℝ)^(E u) := by
  obtain ⟨h1,h2,h3⟩ := max_base hu ht
  have hmax : k + v u t + 2 + B u t^H u t ≤ 4 * B u t^H u t := by omega
  rw [log_cost_eq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (budget_real hu ht)
  refine le_trans (log_le_log (by positivity) ?_) (base_log hu ht)
  exact_mod_cast hmax

theorem log_cost_all (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) (hk : 2 ≤ k) :
    log (cost k (m u t) (B u t) (H u t) (w u) t) ≤
      (1+log k) * (2:ℝ)^(E u) := by
  obtain ⟨_,h2,h3⟩ := max_base hu ht
  let y := B u t^H u t
  have hky := Nat.le_mul_of_pos_left y (by omega : 0 < k)
  have hky' := Nat.le_mul_of_pos_right k (by unfold y; omega : 0 < y)
  have hmax : k + v u t + 2 + y ≤ k * (4*y) := by
    rw [Nat.mul_left_comm k 4]
    unfold y at *
    omega
  have hp : 0 < (4*y:ℕ) := base_positive u t
  have hk0 : 0 < k := by omega
  have hlog : log (↑(k + v u t + 2 + y : ℕ) : ℝ) ≤
      (1+log (k:ℝ)) * (2:ℝ)^(64*u^6) := by
    refine (log_le_log (by positivity) (show _ ≤ (↑(k*(4*y) : ℕ):ℝ) by exact_mod_cast hmax)).trans ?_
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity), add_mul, one_mul, add_comm]
    exact add_le_add (base_log hu ht) (le_mul_of_one_le_right (log_natCast_nonneg _)
      (one_le_pow₀ (by norm_num)))
  rw [log_cost_eq]
  refine (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (budget_real hu ht) (add_nonneg zero_le_one (log_natCast_nonneg _))

end Scales.Convolution.Num
