import DTransferState

/-! A stage resolves one fixed family of tasks. Its input penalty includes
the cost of every loss of valid points throughout this stage. -/
noncomputable section
namespace Scales.Double.Schedule
open Scales.Upper Real Finset Transport Transport.Walk Transfer
open scoped BigOperators Classical

def factor (n : ℕ) := (1000*(n:ℝ))^(n+2)

variable {p n k H : ℕ} {T R : Type} [NeZero p] [Fintype R]

def Stage (d : Data n p k H T R) (G : ℕ) (L Ltop D γ : ℝ) : Prop :=
  ∀ (C : Menu (Fin n) (ZMod p)) (N : ℕ) [NeZero N]
    (o : Fin n → ZMod p) (v : ℕ) (E : Finset (Index N n))
    (g : (Fin n → ZMod p) → ℝ) (pen : ℝ),
    (∀ i, (C i).card ≤ n*G) → D^2 ≤ log N → Ready d C o v E L n →
    0 < v → v*N ≤ p → (∀ y, |g y| ≤ 1) → 2 ≤ pen →
      ∃ (C' : Menu (Fin n) (ZMod p)) (U : ℕ) (_ : NeZero U)
        (o' : Fin n → ZMod p) (e : ℕ) (Z : Finset (Index U n)),
        C ≤ C' ∧ (∀ i, (C' i).card ≤ (C i).card + G) ∧
        0 < e ∧ e*U ≤ N ∧ log N / D ≤ log U ∧
        Resolved d C' o' (v*e) Z Ltop ∧
        (∀ z ∈ Z, ∃ x ∈ E, physical o' (↑(v*e) : ZMod p) z = physical o v x) ∧
        payoff g o v E (pen * factor n) ≤ payoff g o' (v*e) Z pen + pen * factor n * γ

end Scales.Double.Schedule
