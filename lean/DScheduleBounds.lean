import DScheduleChoice
import DInitialChance

/-! Bounding offsets, lists and width losses uniformly. -/
noncomputable section
namespace Scales.Double.Schedule
open Scales.Upper Real Finset Transport Transport.Walk Transfer
open scoped BigOperators Classical

open Delete
namespace Parameters
variable {n p k H i s b r : ℕ} {a M α : ℝ}

theorem size (hM : 2 ≤ M) (hn : 1 ≤ n) :
    (make hn (base n hM)).D^(n+4) ≤ Order.cost 66 n M := by
  change (scale 38 n (scale 25 n M) ^ (n+1))^(n+4) ≤ scale 66 n M
  have hh : (n+1)*(n+4) ≤ (n+2)^3 := by
    have h2 : n+4 ≤ (n+2)^2 := by nlinarith
    rw [show (3:ℕ) = 1+2 by decide,pow_add,pow_one]
    exact Nat.mul_le_mul (by omega) h2
  rw [show scale 38 n (scale 25 n M) = scale (25+38) n M from compose n 25 38 M,
    ← pow_mul]
  exact grow (25+38) 3 (by linarith : 1 ≤ M) hh

theorem enough {u : Frame n} {r : ℕ} (hr : (r:ℝ) ≤ u.S) :
    (r:ℝ) * (1+exp u.X)^(n+1) ≤ exp u.D := by
  have hX0 := u.X0
  have h1 := u.X1
  have h2 := u.c2.trans u.SX
  have h3 : 4 ≤ u.X := u.c4.trans u.SX
  have hr' := hr.trans (u.SX.trans (le_trans (by linarith : u.X ≤ u.X+1) (add_one_le_exp _)))
  have he : 1 + exp u.X ≤ exp (2*u.X) := by
    rw [two_mul,exp_add]
    nlinarith only [add_one_le_exp u.X,h2]
  have hh : u.X^3 ≤ u.D := by
    have h₀ : 3 ≤ (n+2)^20 := le_trans (by decide : 3 ≤ 2^20)
      (Nat.pow_le_pow_left (by omega) _)
    exact ((pow_le_pow_right₀ h1 h₀).trans u.width).trans u.FD
  have hn : (n:ℝ)+1 ≤ u.X := by linarith only [u.axes,u.SX]
  calc
    _ ≤ exp u.X * exp (2*u.X)^(n+1) :=
      mul_le_mul hr' (pow_le_pow_left₀ (by positivity) he _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_nat_mul,← exp_add,exp_le_exp]
      push_cast
      apply le_trans _ hh
      have h1' : u.X ≤ u.X^2 := le_self_pow₀ h1 (by norm_num)
      have h2' := mul_le_mul_of_nonneg_right hn hX0.le
      have h3' := mul_le_mul_of_nonneg_right h3 (sq_nonneg u.X)
      linarith only [h1',h2',h3',hX0]

def baseCount (r k : ℕ) := (r*(k+1)^2)^2

theorem baseCount_cast (r k : ℕ) : Delete.cost r k ^ 2 = (baseCount r k:ℝ) := by
  simp [baseCount,Delete.cost]

structure Packet (u : Frame n) (r k H : ℕ) : Prop where
  ell : (Delete.ell k H:ℝ) ≤ u.S
  rank : (r:ℝ) ≤ u.S
  rows : (↑(r * Delete.ell k H ^ n:ℕ):ℝ) ≤ u.S
  base : (baseCount r k:ℝ) ≤ u.S
  chance : (1000 * n * (Delete.ell k H:ℝ)^4/u.η)^n * (1/2)^H ≤ u.γ

theorem packet (hn : 1 ≤ n) (h : Base n a)
    (hr : (r:ℝ) ≤ a) (hk : (k:ℝ) ≤ a) :
    Packet (make hn h) r k ⌈(length n a)^2⌉₊ := by
  obtain ⟨he,hc⟩ := Initial.chance_bounds hn h.large hk (length_upper h)
    (length_lower h) le_rfl (small_eta h)
  have ha := h.one
  have ha0 := h.pos
  have hd : 32 ≤ (n+2)^5 := le_trans (by decide : 32 ≤ 2^5) (Nat.pow_le_pow_left (by omega) _)
  have hh : 32*(n+2) ≤ (n+2)^6 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ hd
  have h₆ : a^6 ≤ scale 6 n a := pow_le_pow_right₀ ha (by omega : 6 ≤ (n+2)^6)
  refine ⟨he.trans h₆,hr.trans (below 6 n ha),?_,?_,hc⟩
  · rw [Nat.cast_mul,Nat.cast_pow]
    apply le_trans (mul_le_mul hr (pow_le_pow_left₀ (by positivity) he n)
      (by positivity) ha0.le)
    rw [← pow_mul,← pow_succ']
    exact pow_le_pow_right₀ ha (by omega : 6*n+1 ≤ (n+2)^6)
  · have hl : (k:ℝ)+1 ≤ a^2 := by nlinarith only [hk,h.large]
    unfold baseCount
    push_cast
    apply le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul hr
      (pow_le_pow_left₀ (by positivity) hl 2) (by positivity) ha0.le) 2)
    rw [show (a * (a^2)^2)^2 = a^10 by ring]
    exact pow_le_pow_right₀ ha (by omega : 10 ≤ (n+2)^6)

#print axioms packet
end Parameters
end Scales.Double.Schedule
