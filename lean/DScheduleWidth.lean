import DScheduleCounts

/-! Width bookkeeping for a stage. Every reduction uses the same
exponent F and chooses an integer width by rounding up. -/
noncomputable section
namespace Scales.Double.Schedule
open Scales.Upper Real Finset Transport Transport.Walk Transfer
open scoped BigOperators Classical

open Delete Records
namespace Frame
variable {n k H p q ρ b : ℕ} {L : ℝ} (u : Frame n)

structure Span (N U : ℕ) : Prop where
  start : u.F^2 ≤ log N
  low : log N / u.F ≤ log U
  high : log U ≤ 2*(log N / u.F)

variable {N U : ℕ}

theorem span (hN : u.F^2 ≤ log N) : ∃ U : ℕ, 0 < U ∧ u.Span N U := by
  let x := log N/u.F
  let w := ⌈exp x⌉₊
  have hw : 0 < w := Nat.ceil_pos.mpr (exp_pos _)
  have hx : u.F ≤ x := (le_div_iff₀ u.F0).mpr (by rw [← sq]; exact hN)
  have h1 : 1 ≤ x := u.F1.trans hx
  exact ⟨w,hw,hN,(le_log_iff_exp_le (by positivity)).mpr (Nat.le_ceil _),
    (log_le_iff_le_exp (by positivity)).mpr (log_ceil h1)⟩

variable {u}

theorem Span.power (s : u.Span N U) [NeZero N] [NeZero U] {i : ℕ}
    (hi : 2*(i:ℝ) ≤ u.F) : U^i ≤ N := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow]
  have hu : (0:ℝ) < U := Nat.cast_pos.mpr (NeZero.pos U)
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  apply (log_le_log_iff (by positivity) hn).mp
  rw [log_pow]
  have h0 := u.F0
  calc
    _ ≤ i*(2*(log N/u.F)) := mul_le_mul_of_nonneg_left s.high (by positivity)
    _ = (2*(i:ℝ))*(log N/u.F) := by ring
    _ ≤ u.F*(log N/u.F) := mul_le_mul_of_nonneg_right hi
        (div_nonneg (log_natCast_nonneg N) h0.le)
    _ = _ := by field_simp

theorem Span.long (s : u.Span N U) : u.F ≤ log U :=
  ((le_div_iff₀ u.F0).mpr (by rw [← sq]; exact s.start)).trans s.low

theorem Span.size (s : u.Span N U) : u.F ≤ U :=
  s.long.trans (log_le_self (by positivity))

theorem Span.tail (s : u.Span N U) : (n:ℝ) ≤ u.γ * U := by
  have ha := u.SA
  have hs := u.S0
  have h₁ : u.S^2 ≤ U :=
    (pow_le_pow_left₀ hs.le ha 2).trans
    ((pow_le_pow_right₀ u.A1 (by decide : 2 ≤ (40:ℕ))).trans
    (u.tasks.trans (u.XF.trans s.size)))
  calc
    _ ≤ 1*u.S := by simpa using u.nle
    _ ≤ u.γ * u.S * u.S := mul_le_mul_of_nonneg_right u.gamma hs.le
    _ ≤ u.γ * U := by
      rw [mul_assoc,← sq]
      exact mul_le_mul_of_nonneg_left h₁ u.positive.le

theorem Span.accuracy (s : u.Span N U) [NeZero U] (hA : L ≤ u.A) :
    4 * exp (u.S^14*L) ≤ U := by
  have hU : (0:ℝ) < U := Nat.cast_pos.mpr (NeZero.pos U)
  apply (log_le_log_iff (by positivity) hU).mp
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
  have ha := u.SA
  have hs := u.S0
  have ha0 := u.A0
  have hh : u.S^14 * L ≤ u.A^15 := by
    rw [pow_succ u.A 14]
    exact mul_le_mul_of_nonneg_left hA (by positivity) |>.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le ha 14) ha0.le)
  have h₁ := le_self_pow₀ u.A1 (by decide : (15:ℕ) ≠ 0)
  have h₂ := u.c4.trans (ha.trans h₁)
  calc
    _ ≤ 2*u.A^15 := by linarith [log_le_self (by norm_num : (0:ℝ) ≤ 4)]
    _ ≤ u.A*u.A^15 := mul_le_mul_of_nonneg_right (u.c2.trans ha) (by positivity)
    _ ≤ _ := by
      rw [← pow_succ']
      exact (pow_le_pow_right₀ u.A1 (by decide : 15+1 ≤ (40:ℕ))).trans
        (u.tasks.trans (u.XF.trans s.long))

theorem Span.sq (s : u.Span N U) [NeZero U] : (U:ℝ) ≤ (↑(U^2:ℕ):ℝ) := by
  rw [Nat.cast_pow]
  exact le_self_pow₀ (u.F1.trans s.size) (by decide)

#print axioms Span.accuracy
end Frame
end Scales.Double.Schedule
