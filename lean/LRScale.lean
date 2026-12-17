import LRBand
import LNBinary

/-! Comparing integer scales to the continuous optimum, uniformly in r. -/
noncomputable section
namespace Scales.Convolution.Num
open Real

def logArea (k r : ℕ) : ℝ := log ((k:ℝ) * log r) / log 2
def optDepth (k r : ℕ) : ℝ := min (sqrt (2*logArea k r/3)) (log k/log 2)

variable {u j t k r : ℕ}

theorem log_band (hk : 2 ≤ k) (hr : 2 ≤ r) (hb : band u k r) :
    6*(u:ℝ)^8-1 ≤ logArea k r ∧ logArea k r ≤ 6*((u:ℝ)+1)^8 := by
  have hr' : (1:ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hl := log_pos hr'
  have hK : (0:ℝ) < K u := by exact_mod_cast K_pos u
  have h1 := log_le_log hK hb.1
  have h2 := log_le_log (by positivity) hb.2.le
  rw [K,Nat.cast_pow,Nat.cast_ofNat,log_pow,mul_assoc,log_mul (by norm_num) (by positivity)] at h1 h2
  push_cast at h1 h2
  have h := log_two_pos
  unfold logArea
  rw [le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith

theorem log_floor (hk : 2 ≤ k) :
    (Nat.log 2 k : ℝ) ≤ log k/log 2 ∧ log k/log 2 ≤ (Nat.log 2 k : ℝ)+1 := by
  have h1 := log_le_log (show (0:ℝ)<2^Nat.log 2 k by positivity)
    (show (2:ℝ)^Nat.log 2 k ≤ k by exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0))
  have h2 := log_le_log (show (0:ℝ)<k by positivity)
    (show (k:ℝ) ≤ 2^(Nat.log 2 k + 1) by exact_mod_cast (Nat.lt_pow_succ_log_self
      (by decide : 1 < 2) k).le)
  rw [log_pow] at h1 h2
  push_cast at h2
  exact ⟨(le_div_iff₀ log_two_pos).mpr h1,(div_le_iff₀ log_two_pos).mpr h2⟩

theorem depth_square_error (hu : 65536 ≤ u) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hb : band u k r) :
    (depth u k:ℝ)^2 ≤ (optDepth k r)^2 + 1 ∧ (optDepth k r)^2 ≤ 2*logArea k r/3 := by
  have hlo := (log_band hk hr hb).1
  have h8 : (1:ℝ) ≤ (u:ℝ)^8 := by exact_mod_cast upow hu 8
  have hL : 0 ≤ 2*logArea k r/3 := by linarith
  have hs := sq_sqrt hL
  have ht : (depth u k:ℝ)^2 ≤ 4*(u:ℝ)^8 := by
    exact_mod_cast depth_sq (depth_bounds u hk).1
  have ht' : (depth u k:ℝ) ≤ log k/log 2 :=
    le_trans (by exact_mod_cast (show depth u k ≤ Nat.log 2 k by unfold depth; omega))
      (log_floor hk).1
  have hs' : 0 ≤ optDepth k r :=
    le_min (sqrt_nonneg _) (div_nonneg (log_natCast_nonneg _) log_two_pos.le)
  refine ⟨?_,(pow_le_pow_left₀ hs' (min_le_left _ _) 2).trans hs.le⟩
  unfold optDepth
  rcases min_choice (sqrt (2*logArea k r/3)) (log k/log 2) with h|h
  · rw [h,hs]
    linarith
  · rw [h]
    exact (pow_le_pow_left₀ (by positivity) ht' 2).trans (by linarith)

end Scales.Convolution.Num
