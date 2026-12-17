import LHSpec
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Lagrange weights for inversion of the evaluation tensors. -/
noncomputable section
namespace Scales.Convolution.Hankel
open Finset Polynomial
open scoped Classical

def divisor (x y : ℝ) := C (x-y)⁻¹ * (X - C y)

def basis {D : ℕ} (s : Finset (Fin D)) (x : Fin D → ℝ) (r : Fin D) :=
  ∏ a ∈ s.erase r, divisor (x r) (x a)

private theorem coeff_mul_shift (p : ℝ[X]) (x y M : ℝ)
    (h : ∀ i, |p.coeff i| ≤ M) (hxy : 1 ≤ |x-y|) (i : ℕ) :
    |(divisor x y * p).coeff i| ≤ (1+|y|)*M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h 0)
  have hs : |(X * p).coeff i| ≤ M := by
    cases i with
    | zero => simpa using hM
    | succ i => simpa using h i
  rw [divisor, mul_assoc, coeff_C_mul, sub_mul, coeff_sub,
    coeff_C_mul, abs_mul, abs_inv]
  have he : |x-y|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hxy
  refine (mul_le_of_le_one_left (abs_nonneg _) he).trans ?_
  rw [add_mul, one_mul]
  refine (abs_sub _ _).trans (add_le_add hs ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

variable {D : ℕ}

def lw (x : Fin D → ℝ) (k r : Fin D) : ℝ :=
  (basis univ x r).coeff k.val

theorem lw_bound (x : Fin D → ℝ) (A : ℝ) (ha : 1 ≤ A)
    (hA : ∀ r, 1 + |x r| ≤ A)
    (hx : ∀ r s, r ≠ s → 1 ≤ |x r - x s|) (k r : Fin D) :
    |lw x k r| ≤ A ^ D := by
  have h : ∀ s : Finset (Fin D), r ∉ s → ∀ i : ℕ,
      |((∏ t ∈ s, divisor (x r) (x t)).coeff i)| ≤ A ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ i
      simp only [prod_empty, card_empty, pow_zero, coeff_one]
      split <;> simp
    | @insert a s has ih =>
      intro hr i
      rw [prod_insert has, card_insert_of_notMem has, pow_succ']
      have h' : r ≠ a ∧ r ∉ s := by simpa using hr
      exact (coeff_mul_shift _ _ _ _ (ih h'.2) (hx r a h'.1) i).trans
        (mul_le_mul_of_nonneg_right (hA a) (pow_nonneg (by linarith) _))
  refine (h (univ.erase r) (notMem_erase _ _) k.val).trans ?_
  exact pow_le_pow_right₀ ha (by simp [card_erase_of_mem])


variable {n : ℕ}

def mon (x : Fin n → Fin D → ℝ) (r i : Grid n D) : ℝ :=
  ∏ v, (x v (r v)) ^ (i v).val

def value (x : Fin n → Fin D → ℝ) (z : Grid n D → ℝ) (r : Grid n D) : ℝ :=
  ∑ i, mon x r i * z i

def wt (x : Fin n → Fin D → ℝ) (k r : Grid n D) : ℝ :=
  ∏ v, lw (x v) (k v) (r v)

theorem tensor_inverse (x : Fin n → Fin D → ℝ)
    (hi : ∀ v k i, ∑ r, lw (x v) k r * (x v r)^i.val = if k = i then 1 else 0)
    (z : Grid n D → ℝ) (k : Grid n D) :
    ∑ r, wt x k r * value x z r = z k := by
  have he (i : Grid n D) : ∑ r, wt x k r * mon x r i = if k = i then 1 else 0 := by
    simp only [wt, mon, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin D)
      (fun v r => lw (x v) (k v) r * (x v r)^(i v).val)]
    simp only [hi]
    split
    next h => simp [h]
    next h =>
      have : ∃ v, k v ≠ i v := Function.ne_iff.mp h
      obtain ⟨v,hv⟩ := this
      exact prod_eq_zero (mem_univ v) (by simp [hv])
  simp only [value, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, he]
  simp

end Scales.Convolution.Hankel
