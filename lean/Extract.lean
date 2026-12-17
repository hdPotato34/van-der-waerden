import Certificate
import Admissible

/-! Input to the global trimming induction. The second spectrum and
the selected domain refer to one fixed graph of the original spectrum. -/

namespace Scales.Upper.Batch
open Finset Real Admissible

def Extract (A : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (U : ℝ), 8 ≤ U → U^A ≤ (p:ℝ) →
    ∀ (c : (Fin (n+1) → ZMod p) → ZMod p → ℂ), IsAdmissible c →
    ∀ (D : Finset (Fin (n+1) → ZMod p)) (f : (Fin (n+1) → ZMod p) → ZMod p),
      (p:ℝ)^(n+1)/(2*U) ≤ (D.card:ℝ) →
      (∀ z ∈ D, 1/U ≤ ‖c z (f z)‖) →
      ∃ (T : Finset (Fin (n+1) → ZMod p)) (g : (Fin n → ZMod p) → ZMod p → ℂ),
        T ⊆ D ∧ (p:ℝ)^(n+1)/U^A ≤ (T.card:ℝ) ∧ IsAdmissible g ∧
        ∀ (h : Fin n → ZMod p) (u v : ZMod p) (l : ℕ), 2 ≤ l →
          (∀ r, 1/U^A ≤ ‖g h r‖ → Quiet (r*v) (exp (-(U^A)) / l)) →
          ∃ a b : ZMod p, ∀ j : ℕ, j < l → Fin.cons (u+v*j) h ∈ T →
            f (Fin.cons (u+v*j) h) = a + b*(u+v*j)

end Scales.Upper.Batch
