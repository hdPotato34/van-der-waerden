import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators

/-!
# Coordinate averages on a rectangle

A coordinate may have its own finite set of values. Parameterizing each
set injectively makes uniform averaging on the product coincide with
uniform averaging on the given rectangle.
-/

noncomputable section
namespace Scales.Upper.Marginal
open Finset
open scoped BigOperators

variable {I H : Type} [Fintype I] [DecidableEq I] {l : ℕ}

private def exchange {Y : I → Type} (i : I) :
    ((∀ k, Y k) × Y i) ≃ ((∀ k, Y k) × Y i) :=
  let e : ((∀ k, Y k) × Y i) → ((∀ k, Y k) × Y i) :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have he : Function.Involutive e := by
    rintro ⟨a, b⟩
    simp [e]
  ⟨e, e, he, he⟩

/-- Evaluation of a uniformly chosen section at any one coordinate
has the uniform law on its fiber. -/
theorem coordinate {Y : I → Type} [∀ k, Fintype (Y k)] [∀ k, Nonempty (Y k)]
    {M : Type} [AddCommMonoid M] [Module ℚ≥0 M] (i : I) (q : Y i → M) :
    (𝔼 a : ∀ k, Y k, q (a i)) = 𝔼 h, q h := by
  calc
    _ = 𝔼 a : ∀ k, Y k, 𝔼 _ : Y i, q (a i) := by simp only [Fintype.expect_const]
    _ = 𝔼 _ : ∀ k, Y k, 𝔼 b : Y i, q b := by
      rw [← expect_product', ← expect_product', univ_product_univ]
      exact Fintype.expect_equiv (exchange (Y := Y) i) _ _ fun _ => rfl
    _ = _ := Fintype.expect_const _

variable {H' : I → Fin l → Type} [∀ i j, Fintype (H' i j)] [∀ i j, Nonempty (H' i j)]

private def pack (φ : ∀ i j, H' i j → H) (a : ∀ i j, H' i j) (i : I) (j : Fin l) :=
  φ i j (a i j)

omit [∀ i j, Nonempty (H' i j)] in
private theorem reindex (S : Finset (I → Fin l → H))
    (φ : ∀ i j, H' i j → H) (hφ : ∀ i j, Function.Injective (φ i j))
    (hs : ∀ ω, ω ∈ S ↔ ∀ i j, ω i j ∈ Set.range (φ i j))
    (q : (I → Fin l → H) → ℂ) :
    (𝔼 ω ∈ S, q ω) = 𝔼 a : ∀ i j, H' i j, q (pack φ a) := by
  symm
  apply expect_nbij (pack φ)
  · intro a _
    exact (hs _).mpr fun i j => ⟨a i j, rfl⟩
  · intro a _
    rfl
  · intro a _ b _ he
    funext i j
    exact hφ i j (congrFun (congrFun he i) j)
  · intro ω hω
    choose a ha using (hs ω).mp hω
    exact ⟨a, mem_univ _, funext fun i => funext fun j => ha i j⟩

/-- Marginal law of one coordinate on a parameterized product rectangle. -/
theorem entry (S : Finset (I → Fin l → H))
    (φ : ∀ i j, H' i j → H) (hφ : ∀ i j, Function.Injective (φ i j))
    (hs : ∀ ω, ω ∈ S ↔ ∀ i j, ω i j ∈ Set.range (φ i j))
    (i : I) (j : Fin l) (q : H → ℂ) :
    (𝔼 ω ∈ S, q (ω i j)) = 𝔼 a, q (φ i j a) := by
  rw [reindex S φ hφ hs]
  unfold pack
  rw [coordinate (Y := fun i => ∀ j, H' i j) i (fun row => q (φ i j (row j)))]
  exact coordinate (Y := H' i) j (fun a => q (φ i j a))

/-- Conditional empirical average expressed as the mean of separate
coordinate averages, indexed by the row and sample number together. -/
theorem rectangle (S : Finset (I → Fin l → H)) (_hS : S.Nonempty)
    (φ : ∀ i j, H' i j → H) (hφ : ∀ i j, Function.Injective (φ i j))
    (hs : ∀ ω, ω ∈ S ↔ ∀ i j, ω i j ∈ Set.range (φ i j))
    (g : I → Fin l → H → ℂ) :
    (𝔼 ω ∈ S, 𝔼 i, 𝔼 j, g i j (ω i j)) =
      𝔼 ij : I × Fin l, 𝔼 a, g ij.1 ij.2 (φ ij.1 ij.2 a) := by
  rw [expect_comm, ← univ_product_univ, expect_product]
  apply expect_congr rfl
  intro i _
  rw [expect_comm]
  exact expect_congr rfl fun j _ => entry S φ hφ hs i j (g i j)

#print axioms coordinate
#print axioms entry
#print axioms rectangle

end Scales.Upper.Marginal
