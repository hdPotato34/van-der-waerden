import Quiet

/-! Certificates with a common budget at each level. A relation may
contain several frequencies at a given row. Each piece is a graph. -/

noncomputable section
namespace Scales.Upper.Batch
open Finset Real
open scoped Classical

abbrev Rel (p n : ℕ) := (Fin n → ZMod p) → ZMod p → Prop

structure Piece (p n : ℕ) where
  A : (Fin (n+1) → ZMod p) → Prop
  f : (Fin (n+1) → ZMod p) → ZMod p
  freq : Rel p n
  slice : ZMod p → Rel p n

variable {n p : ℕ}
local notation "F" => ZMod p

def Piece.Lines (P : Piece p n) (V : ℝ) : Prop :=
  ∀ (h : Fin n → F) (u v : F) (l : ℕ), 2 ≤ l →
    (∀ r, P.freq h r → Quiet (r*v) (exp (-V) / l)) →
    ∃ a b : F, ∀ j : ℕ, j < l → P.A (Fin.cons (u+v*j) h) →
      P.f (Fin.cons (u+v*j) h) = a + b*(u+v*j)

def Piece.Slices (P : Piece p n) : Prop :=
  ∀ x h, P.A (Fin.cons x h) → P.slice x h (P.f (Fin.cons x h))

def Cert (p : ℕ) [NeZero p] (C : ℕ) : (n : ℕ) → ℝ → Rel p n → Prop
  | 0, U, E => ∀ h, ((univ.filter (E h)).card:ℝ) ≤ U^C
  | n+1, U, E =>
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Piece p n),
      (Fintype.card ι:ℝ) ≤ U^C ∧
      (∀ y r, E y r → ∃ i, (P i).A y ∧ r = (P i).f y) ∧
      ∀ i, (P i).Lines (U^C) ∧ (P i).Slices ∧
        Cert p C n (U^C) (P i).freq ∧ ∀ x, Cert p C n (U^C) ((P i).slice x)

end Scales.Upper.Batch
