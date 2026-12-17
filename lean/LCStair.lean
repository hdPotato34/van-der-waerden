import LCRadix
import LSRealize
import LNTest

/-! A common code for every rounded affine progression of a given
length. The bound does not require an active step or a repeated label. -/
noncomputable section
namespace Scales.Convolution.Num
open Pinning Scales.Word
open scoped Classical

variable {k : ℕ}

def Stair (x y : ℝ) (j : Fin k) := ⌊Int.fract x + Int.fract y * j.val⌋

theorem stair_eq (x y : ℝ) (j : Fin k) :
    ⌊x+y*j.val⌋ = ⌊x⌋ + ⌊y⌋*(j.val:ℤ) + Stair x y j := by
  have he : x+y*j.val = Int.fract x + Int.fract y * j.val +
      ((⌊x⌋ + ⌊y⌋*(j.val:ℤ) : ℤ):ℝ) := by
    unfold Int.fract
    push_cast
    ring
  rw [he,Int.floor_add_intCast,add_comm]
  rfl

theorem stair_le (x y : ℝ) (j : Fin k) : |Stair x y j| ≤ (k:ℤ) := by
  have hl : 0 ≤ Int.fract x + Int.fract y*j.val :=
    add_nonneg (Int.fract_nonneg _) (mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg _))
  have hu : Int.fract x + Int.fract y*j.val < (k:ℝ) := by
    have h := add_lt_add_of_lt_of_le (Int.fract_lt_one x)
      (mul_le_mul_of_nonneg_right (Int.fract_lt_one y).le (Nat.cast_nonneg j.val : (0:ℝ) ≤ j.val))
    rw [one_mul,add_comm 1] at h
    exact h.trans_le (by exact_mod_cast j.isLt)
  rw [Stair,abs_of_nonneg (Int.floor_nonneg.mpr hl)]
  exact Int.floor_le_floor hu.le |>.trans (by simp)

theorem stair_code {X : Type} (hk : 2 ≤ k) (a d : X → ℝ) :
    Coded (fun x => Stair (k:=k) (a x) (d x)) (Word.size k 2 k ^ 2) := by
  let v := fun x (i : Bool) => if i then Int.fract (d x) else Int.fract (a x)
  have hv (x : X) (i : Bool) : |v x i| ≤ 1 := by
    unfold v
    split <;> rw [abs_of_nonneg (Int.fract_nonneg _)] <;> exact (Int.fract_lt_one _).le
  let F := fun x (j : Fin k) => Int.fract (a x) + Int.fract (d x) * j.val
  have hF (j : Fin k) : Rep v (fun x => F x j) k := by
    refine ⟨fun i => if i then (j.val:ℤ) else 1,fun i => ?_,fun x => ?_⟩
    · cases i <;> simp; omega
    · simp [F,v,mul_comm,add_comm]
  have h := floors F hv hF
  rw [Fintype.card_fin,Fintype.card_bool] at h
  exact h

theorem staircase_coded (u p : ℕ) (hk : 2 ≤ k) :
    Coded (fun a : ℤ × ℕ => fun i : Fin k =>
      label u (2*u^4) p (sample u p (a.1+(i.val:ℤ)*(a.2:ℤ)))) (stairCost u k) := by
  let x := fun a : ℤ × ℕ => (a.1:ℝ)/A u
  let y := fun a : ℤ × ℕ => (a.2:ℝ)/A u
  refine Carry.by_fibre (stair_code hk x y) (fun a => ?_)
  let e := Stair (k:=k) (x a) (y a)
  let X := {z : ℤ × ℕ // Stair (k:=k) (x z) (y z) = e}
  let f := fun (z : X) (j : Fin k) => sample u p (z.val.1+(j.val:ℤ)*(z.val.2:ℤ))
  refine template u (2*u^4) p hk e (stair_le _ _) f (fun z => ?_)
  refine ⟨(lambda u p:ℝ)*⌊x z.val⌋,(lambda u p:ℝ)*⌊y z.val⌋,lambda u p,fun j => ?_⟩
  have he : f z j = (lambda u p:ℤ) *
      (⌊x z.val⌋ + ⌊y z.val⌋*(j.val:ℤ) + e j) := by
    unfold f sample
    rw [grid_floor]
    change _ * ⌊x z.val + y z.val*j.val⌋ = _
    rw [stair_eq _ _ j,show Stair (k:=k) (x z.val) (y z.val) = e from z.property]
  rw [he]
  push_cast
  ring

#print axioms staircase_coded
end Scales.Convolution.Num
