import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-! Shared finite data for the integer projection argument.
A row may occur at several offsets. Use separate indices for each such occurrence. -/
namespace Scales
noncomputable section
open Finset

def dot {D : ℕ} (p : Fin D → ℤ) (x : Fin D → ℝ) : ℝ := ∑ i, p i * x i
def mass {D : ℕ} (x : Fin D → ℝ) : ℝ := ∑ i, (x i)^2

structure Table (D S : ℕ) (ι : Type) where
  row : ι → Fin D → ℤ
  c : ι → ℤ
  pairs : Fin (2*S+1) → Finset (ι × ι)
  same : ∀ s, ∀ e ∈ pairs s, c e.1 = c e.2

namespace Table
variable {D S : ℕ} {ι : Type} (T : Table D S ι)

def energy (s : Fin (2*S+1)) (y : ι → ℝ) : ℝ :=
  ∑ e ∈ T.pairs s, (T.c e.1 : ℝ) * y e.1 * y e.2

def bounds (B : ℕ) : Prop :=
  (∀ (s : Fin (2*S+1)) (x : Fin D → ℝ),
    (B : ℝ)^s.val * mass x / 2 ≤ T.energy s (fun p => dot (T.row p) x) ∧
    T.energy s (fun p => dot (T.row p) x) ≤ 100 * (B : ℝ)^s.val * mass x) ∧
  (∀ s, ∀ e ∈ T.pairs s, ∀ (x : Fin D → ℝ),
    (dot (T.row e.1) x)^2 ≤ (B : ℝ)^s.val * mass x ∧
    (dot (T.row e.2) x)^2 ≤ (B : ℝ)^s.val * mass x)

def vals (θ : Fin D → ℝ) (n : ℕ) (p : ι) : ℝ :=
  Int.fract (dot (T.row p) θ * n)

def cell (U : ℕ) (x : ℝ) : ℤ := ⌊(U : ℝ) * Int.fract x⌋

abbrev Label (D S : ℕ) (ι : Type) :=
  (Fin D → ℤ) × (ι → ℤ) × (ι → ℤ) × (Fin (2*S+1) → ℤ)

def label (U : ℕ) (θ : Fin D → ℝ) (n : ℕ) : Label D S ι :=
  (fun i => cell U (θ i * n),
   fun p => cell U (dot (T.row p) θ * n),
   fun p => cell U ((T.c p : ℝ) * dot (T.row p) θ * n),
   fun s => cell U (T.energy s (T.vals θ n)))

def word (U : ℕ) (θ : Fin D → ℝ) (k : ℕ) (a : ℕ × ℕ) (i : Fin k) : Label D S ι :=
  T.label U θ (a.1 + i.val * a.2)

def radix (D Q : ℕ) (i : Fin D) : ℝ := 1 / (Q : ℝ)^(i.val+1)

end Table
end
end Scales
