import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed truncation in the relative density step. The hypotheses include
the upper estimate after replacing the k-1 remaining factors with the
exceptional slot fixed, and the upper bound for a partition-measurable
test under failure of a density increment. -/
namespace Scales.Upper.Tail
open Finset
noncomputable section
variable {Ω : Type} [Fintype Ω]

private theorem cut_lip (a b U : ℝ) :
    |min a U - min b U| ≤ |a-b| := by
  have hl := le_abs_self (a-b)
  have hr := neg_le_abs (a-b)
  rcases le_total a U with ha|ha <;> rcases le_total b U with hb|hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb]
    apply abs_le.mpr
    constructor <;> linarith [abs_nonneg (a-b)]
  · rw [min_eq_right ha, min_eq_left hb]
    apply abs_le.mpr
    constructor <;> linarith [abs_nonneg (a-b)]
  · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]
    exact abs_nonneg _

private theorem pointwise (z T V U D : ℝ) (hz : |z| ≤ 1)
    (hu : 0 ≤ U) (hd : 0 ≤ D) (hs : 0 < D → U ≤ T)
    (hD : 0 < z → U < T → D = 1) :
    z * T ≤ z * U + (-z) * (U - min V U) + |T - V| + D * T := by
  have hpos : 0 ≤ D * T := by
    rcases hd.eq_or_lt with h|h
    · rw [← h, zero_mul]
    exact mul_nonneg hd (hu.trans (hs h))
  have hlt : z * (T - min T U) ≤ D * T := by
    rcases le_or_gt T U with h|h
    · rw [min_eq_left h, sub_self, mul_zero]
      exact hpos
    rw [min_eq_right h.le]
    rcases le_or_gt z 0 with h'|h'
    · exact (mul_nonpos_of_nonpos_of_nonneg h' (sub_nonneg.mpr h.le)).trans hpos
    rw [hD h' h, one_mul]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr h.le)
      ((le_abs_self z).trans hz)).trans (sub_le_self T hu)
  have hcut : z * (min T U - min V U) ≤ |T - V| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans (cut_lip T V U)
  linarith only [hlt, hcut]

/-- In the application z = δ1_I - 1_A, V approximates T, D is the indicator
of the part of I where T > U, and U = 4δ^(k-1). D may depend on T. -/
theorem contradiction (p z T V D : Ω → ℝ) (k ξ τ U : ℝ)
    (hk : 1 ≤ k) (hξ : 0 ≤ ξ) (hτ : 0 < τ) (hsmall : 128*k*ξ ≤ τ)
    (hU : 0 ≤ U) (hU4 : U ≤ 4)
    (hp : ∀ x, 0 ≤ p x) (hz : ∀ x, |z x| ≤ 1)
    (hzero : ∑ x, p x * z x = 0)
    (hd : ∀ x, 0 ≤ D x) (hs : ∀ x, 0 < D x → U ≤ T x)
    (hhot : ∀ x, 0 < z x → U < T x → D x = 1)
    (hstart : τ ≤ ∑ x, p x * (z x * T x))
    (happrox : ∑ x, p x * |T x - V x| ≤ ξ)
    (hreplace : ∑ x, p x * (D x * T x) ≤
        3/4 * (∑ x, p x * (D x * U)) + 9*k*ξ)
    (hupper : ∑ x, p x * ((-z x) * (U - min (V x) U)) ≤ U*ξ + τ/64) : False := by
  have hcut : ∑ x, p x * (D x * U) ≤ ∑ x, p x * (D x * T x) := by
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp x)
    rcases (hd x).eq_or_lt with h|h
    · rw [← h, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (hs x h) (hd x)
  have hsum := sum_le_sum (s := (univ : Finset Ω)) (fun x _ =>
    mul_le_mul_of_nonneg_left
      (pointwise _ _ (V x) _ _ (hz x) hU (hd x) (hs x) (hhot x)) (hp x))
  simp only [mul_add, sum_add_distrib] at hsum
  have hconst : ∑ x, p x * (z x * U) = 0 := by
    simp only [← mul_assoc, ← sum_mul, hzero, zero_mul]
  have h1 : ξ ≤ k*ξ := le_mul_of_one_le_left hξ hk
  have h2 : U*ξ ≤ 4*ξ := mul_le_mul_of_nonneg_right hU4 hξ
  linarith only [h1,h2,hτ,hsmall,hstart,hsum,hconst,hcut,hupper,hreplace,happrox]
end
end Scales.Upper.Tail
#print axioms Scales.Upper.Tail.contradiction
