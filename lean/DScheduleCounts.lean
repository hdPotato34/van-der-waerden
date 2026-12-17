import DScheduleRetention

/-! Sampling meets all tasks at once and keeps the logarithm of the
number of descriptions linear in L. -/
noncomputable section
namespace Scales.Double.Schedule
open Scales.Upper Real Finset Transport Transport.Walk Transfer
open scoped BigOperators Classical

open Delete Records
namespace Frame
variable {n k H p q ρ b : ℕ} {L : ℝ} (u : Frame n)

theorem log_ceil {x : ℝ} (hx : 1 ≤ x) : (⌈exp x⌉₊ : ℝ) ≤ exp (2*x) := by
  have he : 2 ≤ exp x := by linarith [add_one_le_exp x]
  rw [two_mul,exp_add]
  nlinarith [Nat.ceil_lt_add_one (exp_pos x).le]

theorem samples_upper (hL : 1 ≤ L) : (u.samples L:ℝ) ≤ exp (u.S^21*L) := by
  apply le_trans (log_ceil (u.S1.trans (u.under (by decide : (20:ℕ)≠0) hL)))
  exact exp_le_exp.mpr (u.amp 20 u.c2 hL)

theorem anchors_upper (hL : 1 ≤ L) : (u.anchors L:ℝ) ≤ exp (u.S^23*L) := by
  apply le_trans (log_ceil (u.S1.trans (u.under (by decide : (22:ℕ)≠0) hL)))
  exact exp_le_exp.mpr (u.amp 22 u.c2 hL)

theorem four : (4:ℝ)^n ≤ exp (2*u.S) := by
  rw [show (4:ℝ) = 2^2 by norm_num,pow_right_comm,two_mul,exp_add,← sq]
  exact pow_le_pow_left₀ (by positivity) (u.pow_two.trans u.exp_bound) _

theorem sample_enough (hL : 1 ≤ L) (h : 0 < q) (hq : (q:ℝ) ≤ u.X) :
    2*(q:ℝ) ≤ u.γ * keep n L * commonMin n q u.γ L * u.samples L := by
  have h0 := u.S0
  have hg := u.positive
  have hb := u.retain_lower hL
  have hc := u.common_lower h hq hL
  have h2 := u.c2.trans u.exp_bound
  have h3 := hq.trans u.X_exp
  have hm : exp (u.S^20*L) ≤ u.samples L := Nat.le_ceil _
  calc
    _ ≤ exp u.S * exp u.S := by gcongr
    _ ≤ exp (-u.S) * exp (-(u.S^5*L)) * exp (-(u.S^3*L)) * exp (u.S^20*L) := by
      simp only [← exp_add,exp_le_exp]
      linarith only [u.over (by decide : (5:ℕ)<20) u.c8 hL,
        u.below (by decide : (3:ℕ)≤5) hL,u.under (by decide : (3:ℕ)≠0) hL,h0]
    _ ≤ _ := by
      have h1 := u.gamma_floor
      have hb0 := (exp_pos _).trans_le hb
      have hc0 := (exp_pos _).trans_le hc
      gcongr

variable {B : ℝ}

theorem anchor_enough (hL : 1 ≤ L) (hq : (q:ℝ) ≤ u.X) (hB : B ≤ u.S^14*L) :
    q*exp B*u.samples L*4^n*2*n ≤ u.γ * u.anchors L := by
  have h0 := u.S0
  have hg := u.positive
  have hq' := hq.trans u.X_exp
  have hs := u.samples_upper hL
  have hk := u.c2.trans u.exp_bound
  have hn := u.nle.trans u.exp_bound
  have hf := u.four
  have hK : exp (u.S^22*L) ≤ u.anchors L := Nat.le_ceil _
  calc
    _ ≤ exp u.S * exp (u.S^14*L) * exp (u.S^21*L) * exp (2*u.S) * exp u.S * exp u.S := by
      gcongr
    _ ≤ exp (-u.S) * exp (u.S^22*L) := by
      simp only [← exp_add,exp_le_exp]
      linarith only [u.over (by decide : (21:ℕ)<22) u.c8 hL,
        u.below (by decide : (14:ℕ)≤21) hL,u.under (by decide : (21:ℕ)≠0) hL]
    _ ≤ _ := mul_le_mul u.gamma_floor hK (exp_pos _).le hg.le

theorem choices (hL : 1 ≤ L) (hB : B ≤ u.S^14*L) :
    exp B*u.samples L*4^n*(u.anchors L:ℝ)^(2*n) ≤ exp (u.S^30*L) := by
  have h0 := u.S0
  have hs := u.samples_upper hL
  have hf := u.four
  have ha := u.anchors_upper hL
  calc
    _ ≤ exp (u.S^14*L) * exp (u.S^21*L) * exp (2*u.S) * exp (u.S^23*L)^(2*n) := by
      gcongr
    _ ≤ _ := by
      rw [← exp_nat_mul]
      simp only [← exp_add,exp_le_exp]
      push_cast
      have h : 2*(n:ℝ)*(u.S^23*L) ≤ 2*(u.S^24*L) := by
        rw [show u.S^24*L=u.S*(u.S^23*L) by ring,mul_assoc]
        gcongr
        exact u.nle
      linarith only [h,u.over (by decide : (24:ℕ)<30) u.c8 hL,
        u.below (by decide : (14:ℕ)≤21) hL,
        u.below (by decide : (21:ℕ)≤24) hL,u.under (by decide : (21:ℕ)≠0) hL,h0]

#print axioms choices
end Frame
end Scales.Double.Schedule
