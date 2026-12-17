import BalanceCount
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Uniform relative discrepancy on the integers over a growing range of steps. -/
namespace Scales.Convolution.Num
open Real

def InfiniteGood (f : ℤ → Bool) : Prop :=
  ∀ c : ℝ, c < sqrt (8 / (27 * log 2)) → ∀ ε : ℝ, 0 < ε →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ (a : ℤ) (d : ℕ), 1 ≤ d →
      (d:ℝ) ≤ exp (exp (c * sqrt ((log k)^3))) →
      |Scales.Balance.score (fun i : Fin k => a + (i.val:ℤ)*(d:ℤ)) f| ≤ ε * k

end Scales.Convolution.Num
