import DOrderPad
import Blocks

/-! The root payoff may depend on x and on any output of the table.
The mask is computed from the pure shift labels. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

structure Utility (Y : Type) where
  val : ℕ → Y → ℝ
  unit : ∀ x y, 0 ≤ val x y ∧ val x y ≤ 1

def Utility.sub (u : Utility Y) (r v : ℕ) : Utility Y :=
  ⟨fun i => u.val (r+v*i),fun _ _ => u.unit _ _⟩

def Utility.mean (u : Utility Y) (a : Fin N → Y) := 𝔼 x, u.val x.val (a x)

structure Game (p n : ℕ) (A Y : Type) where
  P : Table p n A
  decode : (Vertex n → A) → (Vertex n → A) → Y
  mask : (Vertex n → A) → ℝ
  unit : ∀ z, 0 ≤ mask z ∧ mask z ≤ 1

namespace Game

variable (G : Game p n A Y) (u : Utility Y)

def output (x : F) (h : Fin n → F) :=
  G.decode (fun ω => G.P.phi ω (x+offset h ω)) (fun ω => G.P.psi ω (offset h ω))

def weight (h : Fin n → F) := G.mask (fun ω => G.P.psi ω (offset h ω))

def test (x : ℕ) : Table p n A where
  phi := G.P.phi
  psi := G.P.psi
  phi0 := G.P.phi0
  psi0 := G.P.psi0
  test a b := G.mask b * u.val x (G.decode a b)
  unit _ _ := ⟨mul_nonneg (G.unit _).1 (u.unit _ _).1,
    (mul_le_of_le_one_right (G.unit _).1 (u.unit _ _).2).trans (G.unit _).2⟩

theorem eval (x : ℕ) (h : Fin n → F) :
    (G.test u x).eval (x:F) h = G.weight h * u.val x (G.output (x:F) h) := rfl

variable [NeZero p]

def mass := 𝔼 h, G.weight h

def score (N : ℕ) := 𝔼 h, 𝔼 x : Fin N, (G.test u x.val).eval (x.val:F) h

theorem bounds (N : ℕ) [NeZero N] : 0 ≤ G.score u N ∧ G.score u N ≤ G.mass := by
  refine ⟨expect_nonneg (fun _ _ => expect_nonneg (fun _ _ => (Table.eval_bounds _ _ _).1)),?_⟩
  apply expect_le_expect
  intro h _
  apply expect_le univ_nonempty
  intro x _
  rw [eval]
  exact mul_le_of_le_one_right (G.unit _).1 (u.unit _ _).2

end Game

end Scales.Double.Approx
