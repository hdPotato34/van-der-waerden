import LNParams
import BalanceCount

/-! The absolute discrepancy guarantee on intervals with constant upper labels. -/
noncomputable section
namespace Scales.Convolution
open Num

def BandSigned {β : ℕ → Type} (W : ∀ j, ℤ → β j) (active : ℕ → ℕ → Prop)
    (f : ℤ → Bool) : Prop :=
  ∀ u : ℕ, 65536 ≤ u → ∀ (a : ℤ) (d : ℕ), active u d → ∀ r : ℕ,
    1/(2:ℝ)^u * K (u+3) ≤ (r:ℝ) → r ≤ K (u+3) →
    (∀ j, u+2 ≤ j → ∀ i l : Fin r,
      W j (a + (i.val:ℤ)*(d:ℤ)) = W j (a + (l.val:ℤ)*(d:ℤ))) →
    |Scales.Balance.score (fun i : Fin r => a + (i.val:ℤ)*(d:ℤ)) f| < 1/(2:ℝ)^u * r

end Scales.Convolution
