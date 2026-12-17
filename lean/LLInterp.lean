import LLRoots

/-! Lagrange interpolation, with the numerator and denominator kept separate. -/
noncomputable section
namespace Scales.Convolution
open Polynomial Finset

variable {ι : Type} [DecidableEq ι]

def lagNum (s : Finset ι) (x : ι → ℝ) (i : ι) : ℝ[X] :=
  ∏ j ∈ s.erase i, (X - C (x j))

def lagDen (s : Finset ι) (x : ι → ℝ) (i : ι) : ℝ :=
  ∏ j ∈ s.erase i, (x i - x j)

def lagPoly (s : Finset ι) (x f : ι → ℝ) : ℝ[X] :=
  ∑ i ∈ s, C (f i / lagDen s x i) * lagNum s x i

theorem lagDen_ne_zero (s : Finset ι) (x : ι → ℝ) (hx : Function.Injective x) (i : ι) :
    lagDen s x i ≠ 0 := by
  exact prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (fun he => (mem_erase.mp hj).1 (hx he.symm))

theorem degree_lagNum (s : Finset ι) (x : ι → ℝ) (i : ι) (hi : i ∈ s) :
    (lagNum s x i).natDegree = s.card - 1 := by
  rw [lagNum, natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
  simp [card_erase_of_mem hi]

theorem degree_lagPoly (s : Finset ι) (x f : ι → ℝ) :
    (lagPoly s x f).natDegree ≤ s.card - 1 := by
  exact natDegree_sum_le_of_forall_le s _ fun i hi =>
    (natDegree_C_mul_le _ _).trans (degree_lagNum s x i hi).le

theorem eval_lagPoly (s : Finset ι) (x f : ι → ℝ) (hx : Function.Injective x)
    (i : ι) (hi : i ∈ s) : (lagPoly s x f).eval (x i) = f i := by
  rw [lagPoly, eval_finsetSum, sum_eq_single_of_mem i hi]
  · simp only [eval_mul, eval_C, lagNum, eval_prod, eval_sub, eval_X]
    exact div_mul_cancel₀ _ (lagDen_ne_zero s x hx i)
  · intro j _ hji
    rw [eval_mul, lagNum, eval_prod]
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.mpr ⟨hji.symm, hi⟩)
      (by simp))

theorem eq_lagPoly (s : Finset ι) (x : ι → ℝ) (hx : Function.Injective x)
    (P : ℝ[X]) (hd : P.natDegree < s.card) :
    P = lagPoly s x (fun i => P.eval (x i)) := by
  rw [← sub_eq_zero]
  apply zero_of_eval_nodes s x hx
  · refine (natDegree_sub_le _ _).trans_lt (max_lt hd ?_)
    exact (degree_lagPoly _ _ _).trans_lt (by omega)
  · intro i hi
    rw [eval_sub, eval_lagPoly s x _ hx i hi, sub_self]

theorem top_lagPoly (s : Finset ι) (x f : ι → ℝ) :
    (lagPoly s x f).coeff (s.card - 1) = ∑ i ∈ s, f i / lagDen s x i := by
  rw [lagPoly, finsetSum_coeff]
  apply sum_congr rfl
  intro i hi
  have hm : (lagNum s x i).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  rw [coeff_C_mul, ← degree_lagNum s x i hi, hm.coeff_natDegree, mul_one]

theorem top_eq_lagSum (s : Finset ι) (x : ι → ℝ) (hx : Function.Injective x)
    (P : ℝ[X]) (hd : P.natDegree < s.card) :
    P.coeff (s.card - 1) = ∑ i ∈ s, P.eval (x i) / lagDen s x i := by
  exact (congrArg (fun Q : ℝ[X] => Q.coeff (s.card - 1))
    (eq_lagPoly s x hx P hd)).trans (top_lagPoly _ _ _)

end Scales.Convolution
