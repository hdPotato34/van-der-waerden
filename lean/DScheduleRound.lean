import DScheduleInputs
import DTransfer

/-! A unified reduction, including terminal flattening. -/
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

def afterRound (u : Frame n) (i : ℕ) (d : Data n p k H T R)
    (C : Menu (Fin n) (ZMod p)) (o : Fin n → ZMod p)
    (v : ℕ) (E : Finset (Index N n)) : ℕ → Prop
  | 0 => Resolved d C o v E u.X
  | s+1 => Ready d C o v E (u.level (i+1)) s

theorem single_round (hd : u.Fits d b)
    (hi : i ≤ n) (hc : ∀ j, (C j).card ≤ (n+1)*u.G)
    (hN : u.F^2 ≤ log N) (hNp : N ≤ p)
    (h : Ready d C o v E (u.level i) s) (hg : ∀ y, |g y| ≤ 1) (hp : 2 ≤ pen) :
    ∃ (C' : Menu (Fin n) (ZMod p)) (U : ℕ) (_ : NeZero U)
      (o' : Fin n → ZMod p) (e : ℕ) (Z : Finset (Index U n)),
      C ≤ C' ∧ (∀ j, (C' j).card ≤ (C j).card + u.Δ) ∧
      0 < e ∧ e*U ≤ N ∧ log N / u.F ≤ log U ∧
      u.afterRound i d C' o' (v*e) Z s ∧
      (∀ z ∈ Z, ∃ x ∈ E, physical o' (↑(v*e) : ZMod p) z = physical o v x) ∧
      payoff g o v E (100*n*pen) ≤ payoff g o' (v*e) Z pen + 20*pen*u.γ := by
  obtain ⟨U,hU,w⟩ := u.span hN
  let : NeZero U := ⟨hU.ne'⟩
  have hl := u.S1.trans (u.level_min i)
  have hu := u.level_le hi
  have hf := hd.front hi hc
  cases s with
  | zero =>
    have ht := w.terminal hd.tasks hd.rows hu (hd.cost i)
    obtain ⟨C',o',e,Z,hc',hw,he,heU,hr,hE,hg'⟩ :=
      terminal_round h hf hd.base rfl ht hg hp
    exact ⟨C',U,this,o',e,Z,hc',within_card (d:=d) hd.ell hi hw,he,heU,w.low,
      increase hr (hd.final hi), hE,hg'⟩
  | succ s =>
    have ht := w.reduction Fintype.card_pos hd.tasks hl hu (hd.cost i)
    have hr := w.references hd.tasks hl hu
    obtain ⟨C',o',e,Z,hc',hw,he,heU,hr',hE,hg'⟩ :=
      reduce_round h hf hd.base rfl ht hr hNp hg hp
    rw [← u.level_succ i] at hr'
    exact ⟨C',U,this,o',e,Z,hc',within_card (d:=d) hd.ell hi hw,he,heU,w.low,hr',hE,hg'⟩

#print axioms single_round
end Frame
end Scales.Double.Schedule
