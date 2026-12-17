import DScheduleStage
import DEntRefBudget

/-! Numerical conditions for a sequence of arity reductions.
S bounds the quantities that enter multiplicatively, and A bounds the
logarithms of the description counts throughout the stage. The task count
may be as large as X. Its logarithm is at most S. -/
noncomputable section
namespace Scales.Double.Schedule
open Scales.Upper Real Finset Transport Transport.Walk Transfer
open scoped BigOperators Classical

open Delete Records

def allowance (n Δ : ℕ) := (n+1)*Δ

structure Frame (n : ℕ) where
  S : ℝ
  A : ℝ
  X : ℝ
  F : ℝ
  γ : ℝ
  η : ℝ
  Δ : ℕ
  large : 10000 ≤ S
  axes : (n:ℝ)+8 ≤ S
  room : (2:ℝ)^((n+2)^14) ≤ S
  cap : S^(4+30*n) ≤ A
  tasks : A^40 ≤ X
  budget : log X ≤ S
  width : X^((n+2)^20) ≤ F
  positive : 0 < γ
  quarter : γ ≤ 1/4
  reciprocal : 1/γ ≤ S
  stable : 0 ≤ η
  rare : X^10*η ≤ 1
  extra : A^20 ≤ Δ
  count : (↑((1+(n+2)*allowance n Δ)^n:ℕ):ℝ) ≤ X

namespace Frame
variable {n : ℕ} (u : Frame n)

def G := allowance n u.Δ
def D := u.F^(n+1)
def level (i : ℕ) := u.S^(4+30*i)
def tries (L : ℝ) : ℕ := ⌈u.S^5*L⌉₊
def samples (L : ℝ) : ℕ := ⌈exp (u.S^20*L)⌉₊
def anchors (L : ℝ) : ℕ := ⌈exp (u.S^22*L)⌉₊

theorem S1 : 1 ≤ u.S := by linarith [u.large]
theorem S0 : 0 < u.S := zero_lt_one.trans_le u.S1
theorem SA : u.S ≤ u.A := (le_self_pow₀ u.S1 (by positivity)).trans u.cap
theorem A1 : 1 ≤ u.A := u.S1.trans u.SA
theorem A0 : 0 < u.A := u.S0.trans_le u.SA
theorem AX : u.A ≤ u.X := (le_self_pow₀ u.A1 (by norm_num)).trans u.tasks
theorem SX : u.S ≤ u.X := u.SA.trans u.AX
theorem X1 : 1 ≤ u.X := u.S1.trans u.SX
theorem X0 : 0 < u.X := u.S0.trans_le u.SX
theorem XF : u.X ≤ u.F := (le_self_pow₀ u.X1 (by positivity)).trans u.width
theorem F1 : 1 ≤ u.F := u.X1.trans u.XF
theorem F0 : 0 < u.F := u.X0.trans_le u.XF
theorem FD : u.F ≤ u.D := le_self_pow₀ u.F1 (by positivity)
theorem D1 : 1 ≤ u.D := u.F1.trans u.FD
theorem nle : (n:ℝ) ≤ u.S := by linarith [u.axes]
theorem c2 : 2 ≤ u.S := by linarith [u.large]
theorem c4 : 4 ≤ u.S := by linarith [u.large]
theorem c8 : 8 ≤ u.S := by linarith [u.large]
theorem c100 : 100 ≤ u.S := by linarith [u.large]
theorem c1000 : 1000 ≤ u.S := by linarith [u.large]

theorem pow_two : (2:ℝ)^n ≤ u.S :=
  (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show n ≤ (n+2)^14 from
    le_trans (by omega : n ≤ n+2) (le_self_pow₀ (by omega) (by norm_num)))).trans u.room

theorem X_exp : u.X ≤ exp u.S := (log_le_iff_le_exp u.X0).mp u.budget

theorem gamma : 1 ≤ u.γ * u.S := by
  rw [mul_comm]
  exact (div_le_iff₀ u.positive).mp u.reciprocal

theorem level_min (i : ℕ) : u.S ≤ u.level i := le_self_pow₀ u.S1 (by positivity)

theorem level_le {i : ℕ} (hi : i ≤ n) : u.level i ≤ u.A :=
  (pow_le_pow_right₀ u.S1 (show 4+30*i ≤ 4+30*n by omega)).trans u.cap

theorem level_succ (i : ℕ) : u.level (i+1) = u.S^30 * u.level i := by
  unfold level
  rw [← pow_add]
  congr 1
  omega

theorem count_le {q : ℕ} (h : q ≤ (1+(n+2)*u.G)^n) : (q:ℝ) ≤ u.X :=
  (Nat.cast_le.mpr h).trans u.count

theorem tries_le {L : ℝ} (hL : 1 ≤ L) : (u.tries L:ℝ) ≤ u.S^6 * L := by
  have h0 : 1 ≤ u.S^5 * L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ u.S1) hL
  apply le_trans (Nat.ceil_lt_add_one (zero_le_one.trans h0)).le
  rw [show u.S^6 * L = u.S*(u.S^5*L) by ring]
  nlinarith [u.c2]

theorem tries_pos {L : ℝ} (hL : 1 ≤ L) : 1 ≤ u.tries L :=
  Nat.ceil_pos.mpr (zero_lt_one.trans_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ u.S1) hL))

theorem tries_cap {L : ℝ} (hL : 1 ≤ L) (hA : L ≤ u.A) : (u.tries L:ℝ) ≤ u.A^7 := by
  have := u.S0
  refine (u.tries_le hL).trans ?_
  rw [pow_succ u.A 6]
  have := u.SA
  gcongr

theorem tries_X {L : ℝ} (hL : 1 ≤ L) (hA : L ≤ u.A) : (u.tries L:ℝ) ≤ u.X :=
  (u.tries_cap hL hA).trans ((pow_le_pow_right₀ u.A1 (by norm_num)).trans u.tasks)


theorem jump {L : ℝ} {k H : ℕ} (hL : 1 ≤ L) (hA : L ≤ u.A)
    (he : (ell k H:ℝ) ≤ u.S) :
    ell k H ^ 3 + 8*u.tries L*u.tries L*ell k H ≤ u.Δ := by
  have h₀ := u.A0
  have h₁ := u.A1
  have h₂ : (ell k H:ℝ) ≤ u.A := he.trans u.SA
  have h₃ := u.tries_cap hL hA
  have h₄ := u.c8.trans u.SA
  have h₅ : u.A^3 ≤ u.A^17 := pow_le_pow_right₀ h₁ (by norm_num)
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  apply le_trans _ u.extra
  calc
    _ ≤ u.A^3 + u.A*u.A^7*u.A^7*u.A := by gcongr
    _ ≤ 2*u.A^17 := by
      rw [show u.A*u.A^7*u.A^7*u.A = u.A^16 by ring]
      linarith [pow_le_pow_right₀ h₁ (by norm_num : (16:ℕ) ≤ 17)]
    _ ≤ u.A * u.A^17 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ h₁ (by decide)

theorem card_le {k H : ℕ} {L : ℝ}
    (hL : 1 ≤ L) (hA : L ≤ u.A) (he : (ell k H:ℝ) ≤ u.S)
    (C : Fin n → ℕ) (hc : ∀ i, C i ≤ (n+1)*u.G) :
    (↑(∏ i, (1+C i + ell k H^3 + 8*u.tries L*u.tries L*ell k H) : ℕ):ℝ) ≤ u.X := by
  apply u.count_le
  calc
    _ ≤ ∏ _ : Fin n, (1+(n+2)*u.G) := by
      apply prod_le_prod
      intro i _
      have hG : u.Δ ≤ u.G := Nat.le_mul_of_pos_left _ (by positivity)
      have hδ := (u.jump hL hA he).trans hG
      rw [show (n+2)*u.G = (n+1)*u.G+u.G by ring]
      have := hc i
      omega
    _ = _ := by simp


end Frame
end Scales.Double.Schedule
