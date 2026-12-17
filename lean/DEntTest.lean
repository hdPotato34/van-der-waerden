import DEntGrid
import DTable

/-!
# Disintegrating a table over its moving labels
-/

noncomputable section
namespace Scales.Double.Table
open Finset Entropy Scales.Upper Scales.Upper.CubeDefs Scales.Upper.Fourier
open scoped BigOperators Classical Real

variable {p n : ℕ} [Fact p.Prime] {A : Type} [Fintype A]
local notation "F" => ZMod p
local notation "L" => Vertex n → A
variable (P : Table p (n+1) A) (y : Fin n → ZMod p)

def rowTest (x : F) (a b : L) :=
  P.test (fun ω => if ω 0 then a (Fin.tail ω) else
              P.phi ω (x + offset y (Fin.tail ω)))
         (fun ω => if ω 0 then b (Fin.tail ω) else
              P.psi ω (offset y (Fin.tail ω)))

def rowLaw (a b : L) (x : F) := conditional
  (left (C := fun _ => A) P.moving y) (P.right y) a b x

omit [Fintype A] [Fact p.Prime] in
theorem rowTest_eq (x z t : F) :
    P.rowTest y x (left (C := fun _ => A) P.moving y (z+t)) (P.right y (-t)) =
      P.frozen y x z t := by
  unfold rowTest frozen
  congr 1
  · funext ω
    rw [← Fin.cons_self_tail ω]
    cases ω 0 <;> simp [left, moving, offset_cons, add_assoc]
  · funext ω
    rw [← Fin.cons_self_tail ω]
    cases ω 0 <;> simp [right, offset_cons]

theorem row_expect (x z : F) :
    (𝔼 t, P.frozen y x z t) =
      ∑ a, ∑ b, P.rowLaw y a b z * P.rowTest y x a b := by
  simp only [rowLaw, conditional, expect_mul, ← expect_sum_comm]
  apply Fintype.expect_equiv (Equiv.neg F)
  intro t
  rw [← rowTest_eq]
  simp [flag, ite_mul, mul_ite, sub_eq_add_neg]

def distance (x z : F) := ∑ a, ∑ b, |P.rowLaw y a b x - P.rowLaw y a b z|

theorem replace_point {w : F → ℝ} (hw : ∀ x, |w x| ≤ 1) (x z : F) :
    (𝔼 t, w x * P.eval x (Fin.cons t y)) ≤
      (𝔼 t, w x * P.frozen y x z t) + P.distance y x z := by
  simp_rw [← frozen_self]
  rw [← mul_expect, ← mul_expect, row_expect, row_expect, ← sub_le_iff_le_add', ← mul_sub]
  simp only [distance, ← sum_sub_distrib, ← sub_mul, mul_sum]
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  have hu : |P.rowTest y x a b| ≤ 1 := by
    unfold rowTest
    rw [abs_of_nonneg (P.unit _ _).1]
    exact (P.unit _ _).2
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (hw x)).trans
    (mul_le_of_le_one_right (abs_nonneg _) hu)

end Scales.Double.Table
