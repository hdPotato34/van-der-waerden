import CubeDefs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Tables on nonzero cube vertices, including letters at pure shift addresses. -/
noncomputable section
namespace Scales.Double
open Scales.Upper.CubeDefs
open scoped BigOperators

abbrev Vertex (n : ℕ) := Fin n → Bool
def origin (n : ℕ) : Vertex n := fun _ => false

structure Table (p n : ℕ) (A : Type) where
  phi : Vertex n → ZMod p → A
  psi : Vertex n → ZMod p → A
  phi0 : ∀ a, phi (origin n) a = phi (origin n) 0
  psi0 : ∀ a, psi (origin n) a = psi (origin n) 0
  test : (Vertex n → A) → (Vertex n → A) → ℝ
  unit : ∀ a b, 0 ≤ test a b ∧ test a b ≤ 1

namespace Table
variable {p n : ℕ} {A : Type}
local notation "F" => ZMod p

def eval (P : Table p n A) (x : F) (h : Fin n → F) : ℝ :=
  P.test (fun ω => P.phi ω (x + offset h ω)) (fun ω => P.psi ω (offset h ω))

lemma eval_bounds (P : Table p n A) (x : F) (h : Fin n → F) :
    0 ≤ P.eval x h ∧ P.eval x h ≤ 1 := P.unit _ _

def score [NeZero p] (P : Table p n A) (w : F → ℝ) :=
  𝔼 h, 𝔼 x, w x * P.eval x h

def moving (P : Table p (n+1) A) (ω : Vertex n) := P.phi (Fin.cons true ω)
def right (P : Table p (n+1) A) (y : Fin n → F) (u : F) (ω : Vertex n) :=
  P.psi (Fin.cons true ω) (-u + offset y ω)

/-- Evaluate the moving part at z and the stationary part at x. -/
def frozen (P : Table p (n+1) A) (y : Fin n → F) (x z t : F) :=
  P.test (fun ω => P.phi ω ((if ω 0 then z else x) + offset (Fin.cons t y) ω))
         (fun ω => P.psi ω (offset (Fin.cons t y) ω))

@[simp] lemma frozen_self (P : Table p (n+1) A) (y : Fin n → F) (x t : F) :
    P.frozen y x x t = P.eval x (Fin.cons t y) := by simp [frozen, eval]

end Table
end Scales.Double
