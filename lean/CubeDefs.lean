import Progression
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Mixed cubes on the ordinary interval and on a prime cycle.
Splitting off a bit exposes a pair of faces. -/
noncomputable section
namespace Scales.Upper.CubeDefs
open Finset
open scoped BigOperators

variable {F : Type} [AddCommMonoid F]

def offset {n : ℕ} (h : Fin n → F) (ω : Fin n → Bool) : F :=
  ∑ i, if ω i then h i else 0

def kernel {n : ℕ} (f : (Fin n → Bool) → F → ℂ) (a : Fin n → F) (t : F) :=
  ∏ ω ∈ univ.erase (fun _ : Fin n => false), f ω (t + offset a ω)

def mixed [Fintype F] {n : ℕ} (f : (Fin n → Bool) → F → ℂ) (t : F) :=
  𝔼 a, kernel f a t

lemma split_prod {R : Type} [CommMonoid R] (s : ℕ) (f : (Fin (s+1) → Bool) → R) :
    (∏ ω ∈ univ.erase (fun _ => false), f ω) =
      f (Fin.cons true (fun _ => false)) *
      ∏ ω ∈ univ.erase (fun _ : Fin s => false),
        (f (Fin.cons false ω) * f (Fin.cons true ω)) := by
  let z : Fin s → Bool := fun _ => false
  let w : Fin (s+1) → Bool := fun _ => false
  let e := Fin.consEquiv (n := s) (fun _ => Bool)
  have hw : e (false, z) = w := by
    change Fin.cons false z = w
    funext i
    cases i using Fin.cases <;> simp [w, z]
  let u := fun x => if x = w then (1 : R) else f x
  have hu : (∏ ω ∈ univ.erase w, f ω) = ∏ ω, u ω := by
    rw [← prod_erase univ (f := u) (a := w) (by simp [u])]
    apply prod_congr rfl
    intro ω h
    exact (ite_eq_right (mem_erase.mp h).1).symm
  rw [hu, ← Equiv.prod_comp e u, Fintype.prod_prod_type, Fintype.prod_bool,
    mul_comm, ← prod_mul_distrib, ← mul_prod_erase _ _ (mem_univ z)]
  have ht (ω) : u (e (true, ω)) = f (e (true, ω)) := by
    simp [u, ← hw]
  rw [ht, show u (e (false, z)) = 1 by simp [hw, u], one_mul]
  congr 1
  apply prod_congr rfl
  intro ω h
  rw [ht, show u (e (false, ω)) = f (e (false, ω)) by
    simp [u, ← hw, (mem_erase.mp h).1]]
  rfl

lemma offset_cons {s : ℕ} (a : F) (h : Fin s → F) (b : Bool)
    (ω : Fin s → Bool) :
    offset (Fin.cons a h) (Fin.cons b ω) =
      (if b then a else 0) + offset h ω := by
  unfold offset
  rw [Fin.sum_univ_succ]
  simp

end Scales.Upper.CubeDefs
