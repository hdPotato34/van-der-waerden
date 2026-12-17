import LBase
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Elementary convolution identities for the carry polynomials. -/
noncomputable section
namespace Scales.Convolution.Carry
open Finset
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G] [Fintype G] {R : Type} [CommSemiring R]

def spike (c : R) (x : G) : R := if x = 0 then c else 0

theorem star_comm (a b : G → R) : starSum a b = starSum b a := by
  funext x
  unfold starSum
  exact Fintype.sum_equiv (Equiv.subLeft x) _ _ (by
    intro i
    change a i * b (x-i) = b (x-i) * a (x-(x-i))
    rw [sub_sub_cancel,mul_comm])

theorem star_assoc (a b c : G → R) :
    starSum (starSum a b) c = starSum a (starSum b c) := by
  funext x
  simp only [starSum,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact Fintype.sum_equiv (Equiv.subRight i) _ _ (by
    intro j
    change a i * (b (j-i) * c (x-j)) = a i * (b (j-i) * c (x-i-(j-i)))
    rw [sub_sub_sub_cancel_right])

theorem star_left (c : R) (a : G → R) (x : G) :
    starSum (spike c) a x = c * a x := by
  simp [starSum,spike]

theorem star_one (a : G → R) : starSum (spike 1) a = a := by
  funext x
  rw [star_left, one_mul]

theorem star_one' (a : G → R) : starSum a (spike 1) = a := by
  rw [star_comm,star_one]

theorem star_of_sum {I : Type} (s : Finset I) (a : I → G → R) (b : G → R) :
    starSum (∑ i ∈ s, a i) b = ∑ i ∈ s, starSum (a i) b := by
  funext x
  simp only [starSum,Finset.sum_apply,Finset.sum_mul]
  rw [sum_comm]

theorem star_sum {I : Type} (s : Finset I) (a : G → R) (b : I → G → R) :
    starSum a (∑ i ∈ s, b i) = ∑ i ∈ s, starSum a (b i) := by
  rw [star_comm,star_of_sum]
  exact sum_congr rfl (fun i _ => star_comm _ _)

theorem star_mix (a b c d : G → R) :
    starSum (starSum a b) (starSum c d) = starSum (starSum a c) (starSum b d) := by
  rw [star_assoc,← star_assoc b c,star_comm b c,star_assoc c b,star_assoc]

theorem star_five (T a b c d : G → R) :
    starSum (starSum T (starSum a b)) (starSum c d) =
      starSum (starSum a c) (starSum (starSum T b) d) := by
  rw [star_assoc,star_mix a b c d,← star_assoc T,star_comm T,
      star_assoc,← star_assoc T]

def liftZ (a : G → ℤ) (x : G) : ℝ := a x

theorem lift_star (a b : G → ℤ) :
    liftZ (starSum a b) = starSum (liftZ a) (liftZ b) := by
  funext x
  simp only [liftZ,starSum,Int.cast_sum,Int.cast_mul]

omit [Fintype G] in
theorem lift_spike (c : ℤ) : liftZ (spike (G:=G) c) = spike (c:ℝ) := by
  funext x
  by_cases h : x = 0 <;> simp [liftZ,spike,h]

def power (a : G → R) : ℕ → G → R
  | 0 => spike 1
  | t+1 => starSum a (power a t)

theorem power_add (a : G → R) (i j : ℕ) :
    power a (i+j) = starSum (power a i) (power a j) := by
  induction i with
  | zero => rw [zero_add,power,star_one]
  | succ n ih => rw [Nat.succ_add,power,ih,power,star_assoc]


end Scales.Convolution.Carry
