import DDeleteAverage
import Mathlib.Tactic.Abel

/-!
Independent difference grids. We root a grid at a uniform input and record
the two arrays of displacements from the first nodes. Swapping the root with
any chosen cell and subtracting the new origins is an involution.
-/
noncomputable section
namespace Scales.Double.Delete
open Finset Function
open scoped Classical

abbrev Cell (k : ℕ) := Fin (k+1) × Fin (k+1)
abbrev Draw (G : Type) (k : ℕ) := (Fin k → G) × (Fin k → G)

variable {I G : Type} [DecidableEq I] [AddCommGroup G] {k : ℕ}

/-- The ordinary group grid, with u the row nodes and v the column nodes. -/
def grid (i : I) (t : I → G) (u v : Fin (k+1) → G) (c : Cell k) :=
  update t i (v c.1 - u c.2)

/-- Pin the two first nodes and draw the others independently. -/
def pinned (i : I) (t : I → G) (u v : G) (z : Draw G k) : Cell k → I → G :=
  grid i t (Fin.cons u z.1) (Fin.cons v z.2)

def pad (a : Fin k → G) : Fin (k+1) → G := Fin.cons 0 a

def centered (i : I) (w : (I → G) × Draw G k) (c : Cell k) :=
  update w.1 i (w.1 i + pad w.2.2 c.1 - pad w.2.1 c.2)

theorem centered_root (i : I) (w : (I → G) × Draw G k) :
    centered i w (0,0) = w.1 := by
  simp [centered,pad]

def shift (j : Fin (k+1)) (a : Fin k → G) (l : Fin k) :=
  pad a (Equiv.swap 0 j l.succ) - pad a j

theorem pad_shift (j : Fin (k+1)) (a : Fin k → G) (l : Fin (k+1)) :
    pad (shift j a) l = pad a (Equiv.swap 0 j l) - pad a j := by
  cases l using Fin.cases with
  | zero => simp [pad]
  | succ l => simp [pad,shift]

theorem shift_twice (j : Fin (k+1)) (a : Fin k → G) :
    shift j (shift j a) = a := by
  funext l
  change pad (shift j a) _ - pad (shift j a) j = a l
  rw [pad_shift,pad_shift]
  simp [pad]

def reroot (i : I) (c : Cell k) (w : (I → G) × Draw G k) :=
  (centered i w c, shift c.2 w.2.1, shift c.1 w.2.2)

def permute (c : Cell k) : Equiv.Perm (Cell k) :=
  Equiv.prodCongr (Equiv.swap 0 c.1) (Equiv.swap 0 c.2)

theorem centered_perm (i : I) (c : Cell k) (w : (I → G) × Draw G k) (b : Cell k) :
    centered i w b = centered i (reroot i c w) (permute c b) := by
  simp only [centered,reroot,permute,Equiv.prodCongr_apply,update_self,update_idem,
    pad_shift,Prod.map,Equiv.swap_apply_self]
  congr 1
  abel

theorem reroot_involutive (i : I) (c : Cell k) : Involutive (reroot (G := G) i c) := by
  intro w
  have h := centered_perm i c w (0,0)
  rw [centered_root,show permute c (0,0) = c by simp [permute]] at h
  apply Prod.ext
  · exact h.symm
  · exact Prod.ext (shift_twice _ _) (shift_twice _ _)

theorem centered_rooted (i : I) : Rooted (centered (G := G) (k := k) i) (0,0) := by
  refine ⟨centered_root i,fun c =>
    ⟨⟨_,_,reroot_involutive i c,reroot_involutive i c⟩,permute c,?_,centered_perm i c⟩⟩
  simp [permute,Prod.map]

/-- Translating each fresh node independently preserves the uniform law. -/
def translate (u v : G) : Equiv.Perm (Draw G k) where
  toFun z := (fun j => u + z.1 j, fun j => v + z.2 j)
  invFun z := (fun j => z.1 j - u, fun j => z.2 j - v)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

theorem cons_translate (u : G) (a : Fin k → G) (j : Fin (k+1)) :
    Fin.cons (α := fun _ => G) u (fun l => u + a l) j = u + pad a j := by
  cases j using Fin.cases <;> simp [pad]

theorem centered_pinned (i : I) (t : I → G) {u v : G} (he : v - u = t i)
    (z : Draw G k) :
    centered i (t,z) = pinned i t u v (translate u v z) := by
  funext c
  simp only [centered,pinned,grid,translate,Equiv.coe_fn_mk,cons_translate,← he]
  congr 1
  abel

end Scales.Double.Delete
