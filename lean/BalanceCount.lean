import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite exponential moment estimate
For a word in which each letter occurs at most twice, count the Boolean
sign tables whose discrepancy is at least εk. The proof sums over the
whole finite function space, so no probability space is needed.
-/
noncomputable section
namespace Scales.Balance
open scoped Classical
open Finset Real

variable {α : Type} {k : ℕ} {ε : ℝ}

def sign (b : Bool) : ℝ := if b then 1 else -1

def Twice (w : Fin k → α) : Prop :=
  ∀ i j l : Fin k, i < j → j < l → w i = w j → w i = w l → False

def mult (w : Fin k → α) (x : α) : ℝ := (univ.filter fun i => w i = x).card

theorem mult_le {w : Fin k → α} (hw : Twice w) (x : α) : mult w x ≤ 2 := by
  let s := univ.filter fun i => w i = x
  suffices s.card ≤ 2 by unfold mult; exact_mod_cast this
  by_contra! hn
  have hs : 3 ≤ s.card := hn
  let f : Fin 3 ↪o Fin k := s.orderEmbOfCardLe hs
  have he (i : Fin 3) : w (f i) = x := (mem_filter.mp (s.orderEmbOfCardLe_mem hs i)).2
  exact hw _ _ _ (f.strictMono (show (0 : Fin 3) < 1 by decide))
    (f.strictMono (show (1 : Fin 3) < 2 by decide))
    ((he 0).trans (he 1).symm) ((he 0).trans (he 2).symm)

theorem mgf_bit (t n : ℝ) (hn : 0 ≤ n) (hn' : n ≤ 2) :
    ∑ b : Bool, exp (t * n * sign b) ≤ 2 * exp (t^2 * n) := by
  have h := cosh_le_exp_half_sq (t*n)
  rw [cosh_eq] at h
  have hh : (t*n)^2 / 2 ≤ t^2*n := by
    nlinarith [mul_le_mul_of_nonneg_left (show n^2 ≤ 2*n by nlinarith) (sq_nonneg t)]
  rw [Fintype.sum_bool]
  simp only [sign, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
  linarith [Real.exp_le_exp.mpr hh]

variable [Fintype α]

theorem collect (w : Fin k → α) (g : α → ℝ) :
    ∑ x, mult w x * g x = ∑ i, g (w i) := by
  simpa only [mult, sum_const, nsmul_eq_mul] using (Finset.sum_fiberwise' univ w g)

theorem total (w : Fin k → α) : ∑ x, mult w x = k := by
  simpa using collect w (fun _ => 1)

def score (w : Fin k → α) (f : α → Bool) : ℝ := ∑ i, sign (f (w i))

theorem mgf {w : Fin k → α} (hw : Twice w) (t : ℝ) :
    ∑ f : α → Bool, exp (t * score w f) ≤ 2^Fintype.card α * exp (t^2 * k) := by
  calc
    _ = ∏ x : α, ∑ b : Bool, exp (t * mult w x * sign b) := by
      rw [Fintype.prod_sum]
      apply sum_congr rfl
      intro f _
      rw [← Real.exp_sum]
      unfold score
      rw [← collect w (fun x => sign (f x)), mul_sum]
      simp only [mul_assoc]
    _ ≤ ∏ x : α, 2 * exp (t^2 * mult w x) := by
      apply prod_le_prod₀
      · exact fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le
      · exact fun x _ => mgf_bit _ _ (by unfold mult; positivity) (mult_le hw x)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, ← mul_sum, total]

def bad (w : Fin k → α) (ε : ℝ) : Finset (α → Bool) :=
  univ.filter fun f => ε*k ≤ |score w f|

theorem count {w : Fin k → α} (hw : Twice w) (he : 0 < ε) :
    ((bad w ε).card : ℝ) ≤ 2 * exp (-(ε^2) * k / 4) * 2^Fintype.card α := by
  let t := ε/2
  have ht : 0 ≤ t := by unfold t; positivity
  apply le_of_mul_le_mul_right _ (exp_pos (t * (ε*k)))
  calc
    _ = ∑ _f ∈ bad w ε, exp (t * (ε*k)) := by simp
    _ ≤ ∑ f ∈ bad w ε, (exp (t * score w f) + exp (-t * score w f)) := by
      apply sum_le_sum
      intro f hf
      have hh := (mem_filter.mp hf).2
      rcases le_abs.mp hh with h | h
      · exact le_add_of_le_of_nonneg (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left h ht)) (exp_pos _).le
      · apply le_add_of_nonneg_of_le (exp_pos _).le
        rw [neg_mul, ← mul_neg]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)
    _ ≤ ∑ f : α → Bool, (exp (t * score w f) + exp (-t * score w f)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ ≤ 2^Fintype.card α * exp (t^2 * k) + 2^Fintype.card α * exp ((-t)^2 * k) := by
      rw [sum_add_distrib]
      exact add_le_add (mgf hw t) (mgf hw (-t))
    _ = 2 * exp (-(ε^2) * k / 4) * 2^Fintype.card α * exp (t * (ε*k)) := by
      rw [neg_sq, mul_right_comm (2 * _) _ (exp _), mul_assoc (2:ℝ), ← Real.exp_add]
      rw [show -(ε^2) * (k : ℝ) / 4 + t * (ε*k) = t^2*k by unfold t; ring]
      ring

#print axioms count
end Scales.Balance
