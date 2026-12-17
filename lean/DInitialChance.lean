import DInitialBounds

/-! A quadratic number of independent offset blocks pays for the packet
goodness recursion. All logarithms below are natural. -/
noncomputable section
namespace Scales.Double.Initial
open Delete Real

variable {n k : ℕ} {a z η γ : ℝ}

theorem ell_quad (ha : 10000 ≤ a) (hk : k ≤ a) (hz : 0 ≤ z) (hza : z ≤ a) :
    (ell k ⌈z^2⌉₊ : ℝ) ≤ a^6 := by
  have h1 : 1 ≤ a := by linarith
  have h0 : 0 < a := by linarith
  have h2 : 1 ≤ a^2 := one_le_pow₀ h1
  have h3 : 1 ≤ a^3 := one_le_pow₀ h1
  have hh : (⌈z^2⌉₊:ℝ)+1 ≤ 3*a^2 := by
    linarith [Nat.ceil_lt_add_one (sq_nonneg z),pow_le_pow_left₀ hz hza 2]
  unfold ell
  push_cast
  calc
    _ ≤ 1+2*a*(3*a^2) := by gcongr
    _ ≤ 7*a^3 := by linarith
    _ ≤ a^3*a^3 := mul_le_mul_of_nonneg_right
      ((show 7 ≤ a by linarith).trans (le_self_pow₀ h1 (by decide))) (by positivity)
    _ = a^6 := by ring

theorem chance_bounds (hn : 1 ≤ n) (ha : 10000 ≤ a) (hk : k ≤ a)
    (hza : z ≤ a) (hz : 1000*((n:ℝ)+1)*(1+log a) ≤ z)
    (hη : exp (-z) ≤ η) (hγ : exp (-z) ≤ γ) :
    (ell k ⌈z^2⌉₊ : ℝ) ≤ a^6 ∧
    (1000 * n * (ell k ⌈z^2⌉₊ : ℝ)^4 / η)^n * (1/2)^⌈z^2⌉₊ ≤ γ := by
  have h1 : 1 ≤ a := by linarith only [ha]
  have h0 : 0 < a := by linarith only [ha]
  have hl : 0 ≤ log a := log_nonneg h1
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := mul_nonneg hn0.le hl
  have hnz : 1000*((n:ℝ)+1) ≤ z := by linarith only [hz,hl,hs]
  have hlz : 26*log a ≤ z := by linarith only [hz,hl,hs,hn0]
  have hz0 : 0 < z := by linarith only [hnz,hn0]
  have he := ell_quad ha hk hz0.le hza
  have hη0 : 0 < η := (exp_pos _).trans_le hη
  have he0 : 0 < (ell k ⌈z^2⌉₊:ℝ) := by unfold ell; positivity
  have hlog : log (1000 * n * (ell k ⌈z^2⌉₊ : ℝ)^4 / η) ≤ 2*z := by
    rw [log_div (by positivity) hη0.ne',log_mul (by positivity) (by positivity),
      log_mul (by norm_num) hn0.ne',log_pow,Nat.cast_ofNat]
    have hl1 := log_le_log (by norm_num : (0:ℝ)<1000) (show 1000 ≤ a by linarith only [ha])
    have hl2 := log_le_log hn0 (show (n:ℝ) ≤ a by linarith only [hnz,hn0,hza])
    have hl3 := log_le_log he0 he
    rw [log_pow,Nat.cast_ofNat] at hl3
    have hl4 := log_le_log (exp_pos _) hη
    rw [log_exp] at hl4
    linarith only [hl1,hl2,hl3,hl4,hlz]
  refine ⟨he,le_trans ?_ hγ⟩
  apply (log_le_log_iff (by positivity) (exp_pos _)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp]
  have hl4 := log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
  have hm := Nat.le_ceil (z^2)
  linarith only [mul_le_mul_of_nonneg_left hlog hn0.le,
    mul_le_mul_of_nonneg_left hl4 (Nat.cast_nonneg (α := ℝ) ⌈z^2⌉₊),
    mul_le_mul_of_nonneg_right hnz hz0.le,hm,hz0,sq_nonneg z]

#print axioms chance_bounds
end Scales.Double.Initial
