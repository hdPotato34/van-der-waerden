import LNBinary
import LSMoment

/-! Absorption of the word budget by a sign tail on a whole band. -/
namespace Scales.Convolution.Num
open Real Finset

variable {u k t : ℕ}

theorem exp_budget {c : ℕ} {A x : ℝ} (hc : log c ≤ A) (ha : 1 ≤ A)
    (hx : 8*A ≤ x) :
    (c:ℝ) * (8*exp (-x)) < 1 := by
  by_cases hh : c = 0
  · simp [hh]
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h8 : log 8 ≤ (3:ℝ) := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]
    norm_num
    linarith
  have hlt : log c + (log 8 + -x) < 0 := by linarith
  have h := exp_lt_one_iff.mpr hlt
  rw [exp_add, exp_add, exp_log (by positivity), exp_log (by norm_num)] at h
  exact h

theorem E_gap (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) :
    E u + 4 + t + u*2 ≤ 6*u^8 := by
  have h4 : u ≤ u^4 := Nat.le_self_pow (by decide) _
  have h5 : 65536*u^4 ≤ u^5 := ratio hu 4
  have h7 := monoPow hu (by decide : 5 ≤ 7)
  have h8 := monoPow hu (by decide : 7 ≤ 8)
  unfold E
  omega

theorem tail_size {a : ℕ} {ε : ℝ} (he : 1/(2:ℝ)^u ≤ ε)
    (hk : (2:ℝ)^(a + 4 + t + u*2) ≤ k) :
    8 * (2:ℝ)^a ≤ ε^2 * k / (2 * (↑(2^t : ℕ):ℝ)) := by
  have he' := pow_le_pow_left₀ (by positivity) he 2
  rw [Nat.cast_pow, Nat.cast_ofNat]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2*2^t)).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg k))
  rw [div_pow, one_pow, one_div, inv_mul_eq_div, ← pow_mul]
  apply (le_div_iff₀ (by positivity)).mpr
  refine le_trans (le_of_eq ?_) hk
  rw [pow_add, pow_add, pow_add]
  ring

theorem sign_budget {ε : ℝ} (hu : 65536 ≤ u) (ht : t ≤ 2*u^4)
    (hk : K u ≤ k) (hk' : k ≤ K (u+1)) (he : 1/(2:ℝ)^u ≤ ε) :
    (cost k (m u t) (B u t) (H u t) (w u) t : ℝ) *
      (2*exp (-(ε^2)*(k:ℝ)/(2*(↑(2^t : ℕ):ℝ)))) < 1 := by
  have hh : 2 ≤ k :=
    le_trans (Nat.le_self_pow (by have := upos hu; positivity : 6*u^8 ≠ 0) _) hk
  have hsize : (2:ℝ)^(E u+4+t+u*2) ≤ k := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (E_gap hu ht)).trans hk
  have h := exp_budget (log_cost hu ht hh hk') (one_le_pow₀ (by norm_num)) (tail_size he hsize)
  rw [neg_mul, neg_div]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 8) (exp_pos _).le)
    (Nat.cast_nonneg _)) h

end Scales.Convolution.Num
