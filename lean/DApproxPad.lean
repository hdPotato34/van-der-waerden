import DApproxGame

/-! The frozen table uses different starts for stationary and moving
root addresses. Its mask multiplies the prior mask by the shift flags. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

def retarget (P : Table p (n+1) A) (r z : F) : Table p (n+1) A :=
  {P with
    phi := fun ω a => P.phi ω (if ω 0 then a else r-z+a)
    phi0 := by intro a; exact (P.phi0 _).trans (P.phi0 _).symm}

theorem retarget_frozen (P : Table p (n+1) A) (y : Fin n → F) (r z t w : F) :
    (retarget P r z).frozen y (z+w) z t = P.frozen y (r+w) z t := by
  simp only [Table.frozen,retarget]
  congr 1
  funext ω
  cases h : ω 0
  · simp only [Bool.false_eq_true,ite_false]
    congr 1
    ring
  · rfl

namespace Game

variable (G : Game p (n+1) A Y) (u : Utility Y) (o : Fin n → ZMod p)
  (v W q r : ℕ) (z t : ZMod p)

def child : Game q n (Letter A) Y where
  P := pad (retarget G.P (r:F) z) o v W q z t
  decode l b := G.decode
    (fun ω => if ω 0 then (b (Fin.tail ω)).2.1 else (l (Fin.tail ω)).1)
    (fun ω => if ω 0 then (b (Fin.tail ω)).2.2.1 else (b (Fin.tail ω)).1)
  mask b :=
    if ∀ j, (b (single j)).2.2.2 = true then
      G.mask (fun ω => if ω 0 then (b (Fin.tail ω)).2.2.1 else (b (Fin.tail ω)).1)
    else 0
  unit _ := by split; exact G.unit _; norm_num

theorem child_test (j : ℕ) (x : ZMod q) (h : Fin n → ZMod q) :
    ((G.child o v W q r z t).test (u.sub r v) j).eval x h =
    (pad (retarget (G.test u (r+v*j)) (r:F) z) o v W q z t).eval x h := by
  simp only [Table.eval,test,child,Utility.sub,pad,retarget,ite_mul,zero_mul]

theorem child_out (j : ℕ) (h : Fin n → ZMod q) (hh : ¬InBox W h) :
    ((G.child o v W q r z t).test (u.sub r v) j).eval (j:ZMod q) h = 0 := by
  rw [child_test,pad_out _ _ _ _ _ _ _ hh]

theorem child_in [NeZero W] (j : ℕ) (hj : j < W) (i : Fin n → ZMod W)
    (hq : (n+1)*W ≤ q) :
    ((G.child o v W q r z t).test (u.sub r v) j).eval (j:ZMod q) (push q i) =
    (G.test u (r+v*j)).frozen (point o v i) ((r+v*j:ℕ):F) z t := by
  rw [child_test,pad_in _ _ _ _ _ i ⟨j,hj⟩ hq,retarget_frozen,Nat.cast_add,Nat.cast_mul]

end Game
end Scales.Double.Approx
