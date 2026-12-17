import DScheduleWidth

/-! Simultaneous terminal flattening after all nonconstant terms are removed. -/
noncomputable section
namespace Scales.Double.Schedule
open Scales.Upper Real Finset Transport Transport.Walk Transfer
open scoped BigOperators Classical

open Delete Records
namespace Frame
variable {n k H p q ρ b : ℕ} {L : ℝ} (u : Frame n)

theorem constant_cost (hq : (q:ℝ) ≤ u.X) (hr : (ρ:ℝ) ≤ u.S) :
    2*(↑(2*(8*q*ρ+1):ℕ):ℝ) ≤ u.F := by
  have hx := u.X0
  have hxl := u.large.trans u.SX
  have hv := u.X1
  have hr' := hr.trans u.SX
  have h1 : 1 ≤ u.X^2 := one_le_pow₀ hv
  push_cast
  calc
    _ ≤ 2*(2*(8*u.X*u.X+1)) := by gcongr
    _ ≤ 36*u.X^2 := by linarith only [h1]
    _ ≤ u.X^2*u.X^2 := mul_le_mul_of_nonneg_right ((by linarith : 36 ≤ u.X).trans (le_self_pow₀ hv (by decide))) (by positivity)
    _ ≤ _ := by
      rw [← pow_add]
      have hh : 2+2 ≤ (n+2)^20 := le_trans (by decide : 2+2 ≤ 2^20) (Nat.pow_le_pow_left (by omega) _)
      exact (pow_le_pow_right₀ hv hh).trans u.width

variable {u}

theorem finish_error {x N B : ℝ} (hx : 1 ≤ x) (hB : 2*exp B ≤ x)
    {t : ℕ} (hN : x^(2*(t+1)) ≤ N) :
    exp B * (1/x^8+x^t/N^4) ≤ 1/x^4 := by
  have hx0 : 0 < x := by linarith
  have hn0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hw : x^t/N^4 ≤ 1/x^8 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hN 4)
    rw [← pow_mul]
    exact pow_le_pow_right₀ hx (by omega)
  calc
    _ ≤ exp B*(1/x^8+1/x^8) := by gcongr
    _ = (2*exp B)/x^8 := by ring
    _ ≤ x^4/x^8 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact hB.trans (le_self_pow₀ hx (by norm_num))
    _ = _ := by field_simp

variable {U N : ℕ} [NeZero U] [NeZero N]

theorem Span.terminal (s : u.Span N U) (hq : (q:ℝ) ≤ u.X)
    (hr : (ρ:ℝ) ≤ u.S) (hA : L ≤ u.A) {B : ℝ} (hB : B ≤ u.S^14*L) :
    Constants n q ρ N U B u.γ := by
  let t := 8*q*ρ
  have hn : U^(2*(t+1)) ≤ N := s.power (u.constant_cost hq hr)
  have hu : 1 ≤ U := NeZero.pos U
  have hn' : (U:ℝ)^(2*(t+1)) ≤ N := by exact_mod_cast hn
  have hu' := u.F1.trans s.size
  have hB' : 2*exp B ≤ U := le_trans
    (mul_le_mul (by norm_num) (exp_le_exp.mpr hB) (exp_pos _).le (by norm_num)) (s.accuracy hA)
  constructor
  · exact le_trans (Nat.pow_le_pow_right hu (by omega : t+1 ≤ 2*(t+1))) hn
  · calc
      _ ≤ (u.γ*U)*(U:ℝ)^(t+1) :=
        mul_le_mul_of_nonneg_right s.tail (by positivity)
      _ ≤ _ := by
        rw [mul_assoc,← pow_succ']
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_right₀ hu' (by omega : t+1+1 ≤ 2*(t+1))).trans hn') u.positive.le
  · exact finish_error hu' hB' hn'

#print axioms Span.terminal
end Frame
end Scales.Double.Schedule
