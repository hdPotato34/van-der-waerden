import DGuardBudget

/-! A piece of one graph, with row-wise controls in a common admissible
family in one fewer variable. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper Admissible LocalAffine Finset Real
open scoped Classical

structure Piece (n p : ℕ) where
  dom : Finset (Fin (n+1) → ZMod p)
  val : (Fin (n+1) → ZMod p) → ZMod p
  g : (Fin n → ZMod p) → ZMod p → ℂ
  K : (Fin n → ZMod p) → Finset (ZMod p)

variable {n p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

structure Valid (i : Fin (n+1)) (U : ℝ) (P : Piece n p) : Prop where
  adm : IsAdmissible P.g
  size : ∀ h, ((P.K h).card : ℝ) ≤ 2^200 * (log U / log 2)^4
  level : ∀ h, ∀ ξ ∈ P.K h, 1/U^A0 ≤ ‖P.g h ξ‖
  diff : ∀ h, ∃ φ : F → F, ∀ a a' : F,
    i.insertNth a h ∈ P.dom → i.insertNth a' h ∈ P.dom →
    Arc (P.K h) (1/U^A0) (a-a') →
      P.val (i.insertNth a h) - P.val (i.insertNth a' h) = φ (a-a')
  affine : ∀ h, ∀ u v : F, ∀ l : ℕ, 2 ≤ l → Arc (P.K h) ((1/U^A0)/l) v →
    ∃ a d : F, ∀ j : ℕ, j < l → i.insertNth (u+v*j) h ∈ P.dom →
      P.val (i.insertNth (u+v*j) h) = a+d*(u+v*j)

end Scales.Double.Guard
