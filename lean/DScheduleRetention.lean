import DScheduleFront

/-! Bounds for the retained reference sets and paired offset counts. -/
noncomputable section
namespace Scales.Double.Schedule
open Scales.Upper Real Finset Transport Transport.Walk Transfer
open scoped BigOperators Classical

open Delete Records
namespace Frame
variable {n k H p q ρ b : ℕ} {L : ℝ} (u : Frame n)

def keep (n : ℕ) (L : ℝ) := retained n (sigma n L/8) (n+1)

theorem exp_bound : u.S ≤ exp u.S := u.SX.trans u.X_exp

theorem gamma_floor : exp (-u.S) ≤ u.γ := by
  rw [exp_neg,← one_div]
  have h := u.reciprocal.trans u.exp_bound
  rw [one_div_le (exp_pos _) u.positive]
  exact h

theorem below {i j : ℕ} (h : i ≤ j) (hL : 1 ≤ L) : u.S^i * L ≤ u.S^j * L :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ u.S1 h) (by linarith)

theorem amp (i : ℕ) {c : ℝ} (hc : c ≤ u.S) (hL : 1 ≤ L) :
    c*(u.S^i*L) ≤ u.S^(i+1)*L := by
  rw [pow_succ',mul_assoc]
  have := u.S0
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem over {i j : ℕ} (h : i < j) {c : ℝ} (hc : c ≤ u.S) (hL : 1 ≤ L) :
    c*(u.S^i*L) ≤ u.S^j*L := (u.amp i hc hL).trans (u.below h hL)

theorem under {i : ℕ} (hi : i ≠ 0) (hL : 1 ≤ L) : u.S ≤ u.S^i*L :=
  (le_self_pow₀ u.S1 hi).trans (le_mul_of_one_le_right (by have := u.S0;positivity) hL)

theorem sigma_lower (hL : 1 ≤ L) :
    exp (-(u.S^2 * L)) ≤ sigma n L := by
  rw [sigma,neg_mul,exp_le_exp,neg_le_neg_iff]
  calc
    _ ≤ u.S*(2*L) :=
      mul_le_mul u.pow_two (by linarith) (by linarith) u.S0.le
    _ ≤ _ := by
      rw [sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u.c2 (by linarith)) u.S0.le

theorem reference_lower (hL : 1 ≤ L) :
    exp (-(u.S^3 * L)) ≤ sigma n L/8 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<8)]
  calc
    _ ≤ exp (-(u.S^3*L))*exp u.S :=
      mul_le_mul_of_nonneg_left (u.c8.trans u.exp_bound) (exp_pos _).le
    _ ≤ exp (-(u.S^2*L)) := by
      rw [← exp_add,exp_le_exp]
      linarith only [u.under (by norm_num : (2:ℕ)≠0) hL,u.over (by decide : (2:ℕ)<3) u.c2 hL]
    _ ≤ _ := u.sigma_lower hL

theorem retain_lower (hL : 1 ≤ L) :
    exp (-(u.S^5 * L)) ≤ keep n L := by
  have hs := u.S0
  have hpos : 0 < sigma n L / 8 := by unfold sigma; positivity
  have hmax : sigma n L / 8 ≤ 1 := by
    have h0 : sigma n L ≤ 1 := exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
    linarith
  have hr := retained_real n (by positivity) (u.reference_lower hL)
  have h1 : 1 ≤ u.S^3 * L := (u.S1.trans (u.under (by decide) hL))
  have hh : (2:ℝ)^((n+2)^14) * (u.S^3*L+1) ≤ u.S^5*L := by
    calc
      _ ≤ u.S*(u.S^4*L) := mul_le_mul u.room
        (by linarith only [h1,u.over (by decide : (3:ℕ)<4) u.c2 hL]) (by positivity) hs.le
      _ = _ := by ring
  rw [one_div,log_inv] at hr
  rw [keep,← le_log_iff_exp_le (retained_bounds n (n+1) hpos hmax).1]
  linarith only [hr.trans hh]

theorem common_lower (hq : 0 < q) (hx : (q:ℝ) ≤ u.X) (hL : 1 ≤ L) :
    exp (-(u.S^3 * L)) ≤ commonMin n q u.γ L := by
  have hs := u.S0
  have hg := u.positive
  rw [commonMin,toler,le_div_iff₀ (by norm_num),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have h1 := u.c100.trans u.exp_bound
  have h2 := hx.trans u.X_exp
  have h3 : 128 ≤ exp u.S := (by linarith [u.large] : 128 ≤ u.S).trans u.exp_bound
  have hh : exp (-(u.S^3 * L)) * (100*q)*128 ≤ u.γ * sigma n L ^3 := by
    calc
      _ ≤ exp (-(u.S^3 * L)) * (exp u.S*exp u.S)*exp u.S := by gcongr
      _ ≤ exp (-u.S) * (exp (-(u.S^2*L)))^3 := by
        rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp]
        push_cast
        linarith only [u.under (by norm_num : (2:ℕ)≠0) hL,u.over (by decide : (2:ℕ)<3) u.c8 hL, hs]
      _ ≤ _ := mul_le_mul u.gamma_floor (pow_le_pow_left₀ (exp_pos _).le (u.sigma_lower hL) _)
        (by positivity) hg.le
  linarith only [hh]

#print axioms retain_lower
end Frame
end Scales.Double.Schedule
