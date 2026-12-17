import TargetBohr
import MaskDefs

/-! Quadruples with one prescribed coordinate and three unrestricted ones. -/
noncomputable section
namespace Scales.Upper.BohrData
open Finset
open scoped BigOperators

variable {p : ℕ}
local notation "F" => ZMod p

abbrev Point (p : ℕ) := ZMod p × ZMod p
abbrev Triple (p : ℕ) := Point p × Point p × Point p
abbrev Quad (p : ℕ) := Point p × Triple p

def Y (W : F → F → ℝ) (x : Point p) := W x.1 x.2
def R (V : F → F → ℝ) (u : Triple p) := Y V u.1 * Y V u.2.1 * Y V u.2.2
def Z (V W : F → F → ℝ) (x : Quad p) := Y W x.1 * R V x.2

def t' (u : Triple p) := u.1.1 - u.2.1.1 - u.2.2.1
def f' (u : Triple p) := u.1.2 - u.2.1.2 - u.2.2.2
def T (x : Quad p) := x.1.1 + t' x.2
def value (x : Quad p) := x.1.2 + f' x.2

variable [NeZero p]

def fibre (V W : F → F → ℝ) := TargetBohr.proj T (Z V W)
def marginal (V : F → F → ℝ) (x : F) : ℂ := ((∑ r, V x r : ℝ) : ℂ)
def density (V : F → F → ℝ) : ℝ := 𝔼 x, ∑ r, V x r

end Scales.Upper.BohrData
