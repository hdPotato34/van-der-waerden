import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-! Convolutions on a common ambient finite group. With sufficient zero
padding each of the measurements is an ordinary array convolution. -/
noncomputable section
namespace Scales.Convolution
open Finset
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

def starSum {R : Type} [CommSemiring R] (f g : G → R) (x : G) : R :=
  ∑ i : G, f i * g (x-i)

def quad (T : G → ℤ) (y : G → ℝ) : G → ℝ :=
  starSum (starSum (fun i => (T i : ℝ)) y) y

def child (T : G → ℤ) (y : G → ℝ) (x : G) : ℝ :=
  Int.fract (quad T y x)

def record (B H : ℕ) (y : G → ℝ) (x : G) : ℤ :=
  ⌊(B:ℝ)^H * y x⌋

end Scales.Convolution
