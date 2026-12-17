import LNGrowth
import Mathlib.Data.Nat.Log

/-! The parameter bands are uniform in the number of colours. -/
namespace Scales.Convolution.Num
open Real
open scoped Classical

def band (u k r : ℕ) : Prop :=
  (K u : ℝ) ≤ 2*(k:ℝ)*log r ∧ 2*(k:ℝ)*log r < (K (u+1) : ℝ)

def depth (u k : ℕ) := min (2*u^4) (Nat.log 2 k - 1)

variable {u k r t : ℕ}

theorem depth_bounds (u : ℕ) (hk : 2 ≤ k) :
    depth u k ≤ 2*u^4 ∧ 2*2^(depth u k) ≤ k := by
  have hl : 1 ≤ Nat.log 2 k :=
    le_trans (by decide : 1 ≤ Nat.log 2 2) (Nat.log_mono_right hk)
  refine ⟨min_le_left _ _, ?_⟩
  rw [← pow_succ']
  exact (Nat.pow_le_pow_right (by decide) (show depth u k + 1 ≤ Nat.log 2 k by
    unfold depth; omega)).trans (Nat.pow_log_le_self 2 (by omega))

theorem k_le_scale (k : ℕ) (hr : 2 ≤ r) : (k : ℝ) ≤ 2*(k:ℝ)*log r := by
  have h := log_two_half.trans (log_le_log (by norm_num) (show (2:ℝ) ≤ r by exact_mod_cast hr))
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) k)]

theorem band.upper (h : band u k r) (hr : 2 ≤ r) : k ≤ K (u+1) := by
  exact_mod_cast ((k_le_scale k hr).trans h.2.le)

theorem band_exists {j : ℕ} (hk : K j ≤ k) (hr : 2 ≤ r) :
    ∃ u, j ≤ u ∧ band u k r := by
  let x := 2*(k:ℝ)*log r
  have h : ∃ u, x < K (u+1) := by
    obtain ⟨a,ha⟩ := exists_nat_gt x
    refine ⟨a,ha.trans_le ?_⟩
    have he : a ≤ 6*(a+1)^8 := by
      have h8 : a+1 ≤ (a+1)^8 := Nat.le_self_pow (by decide) _
      omega
    exact_mod_cast he.trans Nat.lt_two_pow_self.le
  let i := Nat.find h
  have hi : x < K (i+1) := Nat.find_spec h
  have hj : (K j:ℝ) ≤ x := le_trans (by exact_mod_cast hk) (k_le_scale k hr)
  refine ⟨i,?_,?_,hi⟩
  · by_contra! hc
    exact hi.not_ge (le_trans (by exact_mod_cast K_mono hc) hj)
  · cases hi0 : i with
    | zero => exact le_trans (by exact_mod_cast K_mono (Nat.zero_le j)) hj
    | succ l =>
      have hl : l < Nat.find h := by change l < i; omega
      exact le_of_not_gt (Nat.find_min h hl)

theorem band_margin (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) (h : band u k r) :
    (2:ℝ)^(E u) < (k:ℝ)*log r/(2*2^t) := by
  have h6 : 65536*u^6 ≤ u^7 := ratio hu 6
  have h4 := monoPow hu (by decide : 4 ≤ 6)
  have h7 := monoPow hu (by decide : 7 ≤ 8)
  have hv := upow hu 6
  have he : E u + t + 2 < 6*u^8 := by unfold E; omega
  have ha : (2:ℝ)^(E u + t + 2) < K u := by
    exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) he
  have hb := ha.trans_le h.1
  rw [pow_add, pow_add] at hb
  rw [lt_div_iff₀ (by positivity)]
  linarith only [hb]

#print axioms band_exists
#print axioms band_margin

end Scales.Convolution.Num
