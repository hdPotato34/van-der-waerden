import LBase
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Domain

/-! Root bound for the interpolation arguments. -/
namespace Scales.Convolution
open Polynomial Finset

private theorem sub_eval_factor (x : ℝ) (P : ℝ[X]) :
    X - C x ∣ P - C (P.eval x) := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add P Q hp hq =>
    rw [eval_add, map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    let Q : ℝ[X] := C a * X ^ n
    change _ ∣ Q * X - C ((Q * X).eval x)
    rw [eval_mul, eval_X, map_mul,
      show Q * X - C (Q.eval x) * C x =
        Q * (X - C x) + (Q - C (Q.eval x)) * C x by ring]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

theorem zero_of_eval_nodes {ι : Type} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ)
    (hx : Function.Injective x) (P : ℝ[X]) (hd : P.natDegree < s.card)
    (hv : ∀ i ∈ s, P.eval (x i) = 0) : P = 0 := by
  induction s using Finset.induction_on generalizing P with
  | empty => simp at hd
  | @insert i s hi ih =>
    have hh := sub_eval_factor (x i) P
    rw [hv i (mem_insert_self _ _), map_zero, sub_zero] at hh
    obtain ⟨Q, rfl⟩ := hh
    by_cases hQ : Q = 0
    · simp [hQ]
    rw [natDegree_mul (monic_X_sub_C _).ne_zero hQ, natDegree_X_sub_C,
      card_insert_of_notMem hi] at hd
    refine (hQ (ih Q (by omega) ?_)).elim
    intro j hj
    have he := hv j (mem_insert_of_mem hj)
    rw [eval_mul, eval_sub, eval_X, eval_C] at he
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (fun h => hi (hx h ▸ hj)))

end Scales.Convolution
