import DScheduleTerminal
import DScheduleRef
import DTransferTerminal

/-! One collection of parameters covers all the successive menus and boxes. -/
noncomputable section
namespace Scales.Double.Schedule
open Scales.Upper Real Finset Transport Transport.Walk Transfer
open scoped BigOperators Classical

open Delete
namespace Frame

variable {n p k H i s b N U : ℕ} {T R : Type} [Fintype T] [Nonempty T] [Fintype R]
  [Fact p.Prime] [NeZero n] [NeZero N]
  {d : Data n p k H T R} {C : Menu (Fin n) (ZMod p)} {u : Frame n}
  {o : Fin n → ZMod p} {v : ℕ} {E : Finset (Index N n)}
  {g : (Fin n → ZMod p) → ℝ} {pen : ℝ}

structure Fits (u : Frame n) (d : Data n p k H T R) (b : ℕ) : Prop where
  tasks : (Fintype.card T:ℝ) ≤ u.X
  rows : (Fintype.card R:ℝ) ≤ u.S
  ell : (Delete.ell k H:ℝ) ≤ u.S
  eta : d.η = u.η
  base : d.b^2 = (b:ℝ)
  pos : 1 ≤ b
  size : (b:ℝ) ≤ u.S

def stepsAt (u : Frame n) (i : ℕ) := u.tries (u.level i)

def height (u : Frame n) (i ρ b : ℕ) :=
  Transport.budget ρ (u.stepsAt i) b (u.level i)

omit [Fact p.Prime] [NeZero n] [Nonempty T] in
lemma Fits.cost (hd : u.Fits d b) (i : ℕ) :
    u.height i (Fintype.card R) b ≤ u.S^14*u.level i :=
  u.transport_cost hd.rows hd.pos hd.size (u.S1.trans (u.level_min i))

omit [Fact p.Prime] [NeZero n] [Nonempty T] in
lemma Fits.final (hd : u.Fits d b) (hi : i ≤ n) :
    u.height i (Fintype.card R) b ≤ u.X := by
  have hs := u.S0
  have ha := u.SA
  have hL := u.level_le hi
  calc
    _ ≤ u.S^14*u.level i := hd.cost i
    _ ≤ u.A^14*u.A := by
      have := u.level_min i
      gcongr
      linarith
    _ ≤ u.X := by
      rw [← pow_succ]
      exact (pow_le_pow_right₀ u.A1 (by decide : 14+1 ≤ (40:ℕ))).trans u.tasks

omit [Fact p.Prime] [NeZero n] in
lemma Fits.front (hd : u.Fits d b) (hi : i ≤ n)
    (hc : ∀ j, (C j).card ≤ (n+1)*u.G) :
    Front C k H (Fintype.card T) (u.stepsAt i) (u.stepsAt i) (u.level i) u.X u.γ d.η := by
  rw [hd.eta]
  exact u.front hc Fintype.card_pos hd.tasks hd.ell (u.c2.trans (u.level_min i)) (u.level_le hi)

omit [Fact p.Prime] [NeZero n] [Fintype T] [Nonempty T] [Fintype R] in
lemma within_card {C' : Menu (Fin n) (ZMod p)}
    (he : (ell k H:ℝ) ≤ u.S) (hi : i ≤ n)
    (hw : Within d.A C C' (u.stepsAt i) (u.stepsAt i)) (j : Fin n) :
    (C' j).card ≤ (C j).card + u.Δ := by
  have hc := card_le_card (subset_union_left (s₁:=C' j) (s₂:=core (d.A j)))
  apply (hc.trans (hw j)).trans
  have h := u.jump (u.S1.trans (u.level_min i)) (u.level_le hi) he
  unfold stepsAt
  omega

omit [NeZero n] [NeZero N] [Fintype T] [Nonempty T] in
lemma increase {a b : ℝ} (hr : Resolved d C o v E a) (h : a ≤ b) :
    Resolved d C o v E b := by
  refine ⟨hr.avail,hr.good,?_⟩
  intro j x hx
  obtain ⟨c,e,hc,he,hh⟩ := hr.finish j x hx
  exact ⟨c,e,hc.mono (exp_le_exp.mpr h),he,hh⟩

omit [NeZero n] [Fact p.Prime] in
lemma payoff_lower {a b : ℝ} (h : a ≤ b) :
    payoff g o v E b ≤ payoff g o v E a := by
  unfold payoff
  gcongr

def charge (n s : ℕ) : ℝ := (1000*(n:ℝ))^s

lemma charge_one (s : ℕ) : 1 ≤ charge n s := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
  exact one_le_pow₀ (by linarith)

lemma charge_step (s : ℕ) (hp : 2 ≤ pen) (hg : 0 ≤ u.γ) :
    100*n*(pen*charge n s) ≤ pen*charge n (s+1) ∧
    20*(pen*charge n s)*u.γ + pen*charge n s*u.γ ≤ pen*charge n (s+1)*u.γ := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
  have h0 : 0 ≤ pen*charge n s := mul_nonneg (by linarith) (by linarith [charge_one (n:=n) s])
  rw [show pen*charge n (s+1) = 1000*n*(pen*charge n s) by unfold charge; rw [pow_succ];ring]
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith) h0
  · rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hg
    nlinarith

end Frame
end Scales.Double.Schedule
