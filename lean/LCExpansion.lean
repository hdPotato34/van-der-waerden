import LCShape

/-! Factor a quadratic measurement through products of integer carry arrays.
Real coefficient arrays are multiplied before any reduction modulo one. -/
noncomputable section
namespace Scales.Convolution.Carry
open Finset
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {b : I → ℕ}

def raw (P : Basis I G k) (b : I → ℕ) (L : Slot b → G → ℝ) (j : Fin k) : G → ℝ :=
  ∑ r, starSum (liftZ (P.run (val r) j)) (L r)

def Representation (P : Basis I G k) (b : I → ℕ) (y : Fin k → G → ℝ) : Prop :=
  ∃ L : Slot b → G → ℝ, ∀ j x, y j x = Int.fract (raw P b L j x)

def joinL (L : Slot b → G → ℝ) : Option (Slot b) → G → ℝ
  | none => spike 1
  | some r => L r

def carry (P : Basis I G k) (b : I → ℕ) (L : Slot b → G → ℝ) (j : Fin k) (x : G) : ℤ :=
  -⌊raw P b L j x⌋

theorem exact_sum (P : Basis I G k) (L : Slot b → G → ℝ)
    (N : Fin k → G → ℤ) (hN : N = carry P b L) (j : Fin k) :
    (fun x => Int.fract (raw P b L j x)) =
      ∑ r : Option (Slot b), starSum (liftZ ((P.extend N).run (put r) j)) (joinL L r) := by
  rw [Fintype.sum_option]
  simp only [joinL,Basis.extend_some,Basis.extend_none,star_one']
  funext x
  rw [Pi.add_apply,Int.fract,sub_eq_add_neg,add_comm,hN]
  simp only [liftZ,carry,Int.cast_neg,raw]

def combineL {b : I → ℕ} (T : G → ℤ) (L : Option (Slot b) → G → ℝ)
    (u : Option (Slot b) × Option (Slot b)) : G → ℝ :=
  starSum (starSum (liftZ T) (L u.1)) (L u.2)

def grouped {J K : Type} [Fintype J] (g : J → K) (A : J → G → ℝ) (r : K) :=
  ∑ i ∈ univ.filter (fun i => g i = r), A i

theorem group_sum {J K : Type} [Fintype J] [Fintype K]
    (g : J → K) (A : J → G → ℝ) (C : K → G → ℝ) :
    ∑ r, starSum (C r) (grouped g A r) = ∑ i, starSum (C (g i)) (A i) := by
  simp only [grouped,star_sum,Finset.sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (g i)]
  · simp
  · intro r _ h
    simp [Ne.symm h]
    funext x
    simp [starSum]
  · simp

theorem quad_expansion {J : Type} [Fintype J] (T : G → ℤ)
    (C : J → G → ℤ) (L : J → G → ℝ) :
    quad T (∑ i, starSum (liftZ (C i)) (L i)) =
    ∑ u : J × J, starSum (liftZ (starSum (C u.1) (C u.2)))
      (starSum (starSum (liftZ T) (L u.1)) (L u.2)) := by
  unfold quad
  rw [star_sum univ (fun i => (T i:ℝ)), star_of_sum, Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ => ?_)
  rw [star_sum]
  exact sum_congr rfl fun j _ => by rw [lift_star]; exact star_five _ _ _ _ _

theorem child_rep (P : Basis I G k) (T : G → ℤ) (L : Slot b → G → ℝ)
    (N : Fin k → G → ℤ) (hN : N = carry P b L) (y : Fin k → G → ℝ)
    (hy : ∀ j x, y j x = Int.fract (raw P b L j x)) :
    Representation (P.extend N) (next b) (fun j => child T (y j)) := by
  let g := fun u : Option (Slot b) × Option (Slot b) => merge u.1 u.2
  refine ⟨grouped g (combineL T (joinL L)),fun j x => ?_⟩
  have h := exact_sum P L N hN j
  have he : y j = _ := (funext (hy j)).trans h
  dsimp only
  rw [he,child,quad_expansion,raw,group_sum]
  simp only [combineL,g,val_merge,Basis.combine]

end Scales.Convolution.Carry
