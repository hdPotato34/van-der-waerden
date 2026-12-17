import DInitialSpectral
import DInitialZero
import DInitialChance
import DInitialSizes
import DEntPrepare

/-! The spectral input to the order descent, requiring only the common
stage bound and numerical inequalities. -/
noncomputable section
namespace Scales.Double.Initial
open Scales.Upper Finset Real Entropy Records
open scoped Classical BigOperators

variable {n p k H r G : ℕ} {M α L Ltop D γ η X : ℝ} {A : Type} [Fintype A]
  [Fact p.Prime]

theorem spectral (P : Table p (n+1) A) (hn : 1 ≤ n)
    (hM : 2 ≤ M) (hα : 0 < α) (hα' : α ≤ 1/4)
    (hc : log (Fintype.card (Vertex n → A)) ≤ M)
    (hr : rankBound M α ≤ r)
    (hb : Bounds n p r k H G α (prepCost n M (4*level M α) α) L Ltop D γ η X)
    (hst : Stages n p r k H G L Ltop D γ η)
    (hBp : prepCost n M (4*level M α) α ≤ log p) :
    Order.BoxPayoff (spectrum (C := fun _ => A) P.moving P.right M α) α X := by
  have hcard : (Fintype.card (Vertex n → A):ℝ) ≤ exp M := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (Vertex n → A))).eq_or_lt with h|h
    · exact h.ge.trans (exp_pos _).le
    · exact le_trans (exp_log h).ge (exp_le_exp.mpr hc)
  obtain ⟨E,Q,he,hq,hv,hh⟩ := prepare (witness (C := fun _ => A) P.moving)
    (witness_admissible (C := fun _ => A) P.moving) hcard (by linarith : 1 ≤ M)
    (level_lower hM hα hα') hα hα' hBp
  exact spectral_pos P hn hc hr hb hst (of_witness P he hq hv hh)

#print axioms spectral
#print axioms spectral_zero_cost
end Scales.Double.Initial
