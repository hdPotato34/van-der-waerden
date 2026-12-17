import DScheduleWidth
import DTransferPrepare

/-! All positive-arity hypotheses for one round. -/
noncomputable section
namespace Scales.Double.Schedule
open Scales.Upper Real Finset Transport Transport.Walk Transfer
open scoped BigOperators Classical

open Delete Records
namespace Frame
variable {n k H p q ρ b : ℕ} {L : ℝ} (u : Frame n)

theorem width_exp : 1+2*(n+2)^14 ≤ (n+2)^20 := by
  have h : 1 ≤ (n+2)^14 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h3 : 3 ≤ (n+2)^6 := (by decide : 3 ≤ 2^6).trans
    (Nat.pow_le_pow_left (by omega) _)
  rw [show (20:ℕ) = 6+14 by decide,pow_add]
  exact le_trans (by omega : 1+2*(n+2)^14 ≤ 3*(n+2)^14)
    (Nat.mul_le_mul_right _ h3)

theorem reference_cost (hq : (q:ℝ) ≤ u.X) (hL : 1 ≤ L) (hA : L ≤ u.A) :
    4 * (widthCost q ⌈L⌉₊ n:ℝ) ≤ u.F := by
  have hX := u.SX
  have hA' := hA.trans u.AX
  have hX' := u.c4.trans hX
  have hx : 2+q+L ≤ u.X^2 := by nlinarith
  apply le_trans _ u.width
  calc
    _ ≤ u.X*((u.X^2)^((n+2)^14)) := by
      apply mul_le_mul hX' _ (by positivity) (by linarith)
      exact (widthCost_real q n (by linarith : 0 ≤ L)).trans
        (pow_le_pow_left₀ (by positivity) hx _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_succ',Nat.add_comm _ 1]
      exact pow_le_pow_right₀ u.X1 width_exp

variable {u} {U N : ℕ} [NeZero U]

theorem Span.references [NeZero N] (s : u.Span N U) (hq : (q:ℝ) ≤ u.X)
    (hL : 1 ≤ L) (hA : L ≤ u.A) : References n N q (U^2) L := by
  have hs := u.S0
  have hW := (s.accuracy hA).trans s.sq
  have hWS := u.SX.trans (u.XF.trans (s.size.trans s.sq))
  have hmax : L ≤ u.S^14*L := le_mul_of_one_le_left (by linarith) (one_le_pow₀ u.S1)
  have hr : 4 * exp (u.S^5*L) ≤ ((U^2:ℕ):ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (u.below (by decide : (5:ℕ) ≤ 14) hL)) (by norm_num)) hW
  constructor
  · exact_mod_cast u.axes.trans hWS
  · exact_mod_cast u.pow_two.trans hWS
  · exact (mul_le_mul (by norm_num) (exp_le_exp.mpr hmax) (exp_pos _).le (by norm_num)).trans hW
  · calc
      (4:ℝ) ≤ exp (-(u.S^5*L))*((U^2:ℕ):ℝ) := by
        rw [exp_neg,← div_eq_inv_mul, le_div_iff₀ (exp_pos _)]
        exact hr
      _ ≤ _ := mul_le_mul_of_nonneg_right (u.retain_lower hL) (by positivity)
  · rw [← pow_mul]
    exact s.power (by
      rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc]
      norm_num
      exact u.reference_cost hq hL hA)

theorem Span.reduction (s : u.Span N U) (h : 0 < q) (hq : (q:ℝ) ≤ u.X)
    (hL : 1 ≤ L) (hA : L ≤ u.A) {B : ℝ} (hB : B ≤ u.S^14*L) :
    Reduction n q (U^2) U (u.samples L) (u.anchors L) L B u.γ (patchDensity n L)
      (u.S^30*L) := by
  have hW := (s.accuracy hA).trans s.sq
  have hs := u.S0
  have hn := u.nle
  have h4 := u.c4
  have hl : 4*(n:ℝ) ≤ u.S^2 := by rw [_root_.sq]; gcongr
  refine ⟨le_rfl,?_,?_,?_,u.sample_enough hL h hq,u.anchor_enough hL hq hB,
    ?_,?_,u.choices hL hB⟩
  · rw [Nat.cast_pow,_root_.sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right s.tail (by positivity)
  · exact le_trans (mul_le_mul (by norm_num) (exp_le_exp.mpr hB)
      (exp_pos _).le (by norm_num)) hW
  · exact (exp_pos _).trans_le (u.retain_lower hL)
  · exact (mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ L)).trans
      (u.below (by decide) hL)
  · have hlog : log (4*n) ≤ u.S^14*L :=
      (log_le_self (by positivity)).trans (hl.trans
      ((le_mul_of_one_le_right (by positivity) hL).trans (u.below (by decide) hL)))
    linarith only [hlog,hB,u.over (by decide : (14:ℕ)<30) u.c2 hL]

#print axioms Span.references
#print axioms Span.reduction
end Frame
end Scales.Double.Schedule
