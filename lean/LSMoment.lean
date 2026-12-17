import BalanceCount

/-! Exponential moments and tails for a finite table of signed coefficients. -/
noncomputable section
namespace Scales.Convolution
open scoped Classical
open Finset Real Scales.Balance

variable {α : Type} [Fintype α] {ε : ℝ} {D k : ℕ}

def weightedScore (u : α → ℝ) (f : α → Bool) : ℝ :=
  ∑ x, u x * Balance.sign (f x)

theorem weighted_mgf (u : α → ℝ) {V : ℝ} (hu : ∑ x, (u x)^2 ≤ V) (t : ℝ) :
    ∑ f : α → Bool, exp (t * weightedScore u f) ≤ 2^Fintype.card α * exp (t^2/2 * V) := by
  calc
    _ = ∏ x, ∑ b : Bool, exp (t*u x*Balance.sign b) := by
      rw [Fintype.prod_sum]
      apply sum_congr rfl
      intro f _
      rw [← Real.exp_sum, weightedScore, mul_sum]
      simp only [mul_assoc]
    _ ≤ ∏ x, 2 * exp ((t^2/2) * (u x)^2) := by
      refine prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => (exp_pos _).le)) ?_
      intro x _
      have h := cosh_le_exp_half_sq (t*u x)
      rw [cosh_eq, show (t*u x)^2/2 = t^2/2*(u x)^2 by ring] at h
      rw [Fintype.sum_bool]
      simp only [Balance.sign, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
      linarith
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hu (by positivity))) (by positivity)

def signTail (ε : ℝ) (k D : ℕ) : ℝ := 2*exp (-(ε^2)*k/(2*D))

theorem weighted_count (u : α → ℝ) (hu : ∑ x, (u x)^2 ≤ (D:ℝ)*k)
    (hD : 0 < D) (he : 0 < ε) :
    (((univ.filter (fun f : α → Bool => ε*k ≤ |weightedScore u f|)).card : ℕ) : ℝ) ≤
      signTail ε k D * 2^Fintype.card α := by
  let E := univ.filter (fun f : α → Bool => ε*k ≤ |weightedScore u f|)
  let t := ε/(D:ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  apply le_of_mul_le_mul_right _ (exp_pos (t * (ε*k)))
  calc
    _ = ∑ _f ∈ E, exp (t * (ε*k)) := by simp [E]
    _ ≤ ∑ f ∈ E, (exp (t * weightedScore u f) + exp (-t * weightedScore u f)) := by
      refine sum_le_sum (fun f hf => ?_)
      have h := (mem_filter.mp hf).2
      rcases le_abs.mp h with h | h
      · exact le_add_of_le_of_nonneg (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left h ht)) (exp_pos _).le
      · apply le_add_of_nonneg_of_le (exp_pos _).le
        rw [neg_mul, ← mul_neg]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)
    _ ≤ ∑ f : α → Bool, (exp (t * weightedScore u f) + exp (-t * weightedScore u f)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ ≤ 2^Fintype.card α * exp (t^2/2 * (D*k)) +
        2^Fintype.card α * exp ((-t)^2/2 * (D*k)) := by
      rw [sum_add_distrib]
      exact add_le_add (weighted_mgf u hu t) (weighted_mgf u hu (-t))
    _ = _ := by
      have h : -(ε^2)*(k:ℝ)/(2*D)+t*(ε*k) = t^2/2*((D:ℝ)*k) := by
        unfold t
        field_simp
        ring
      rw [neg_sq, signTail, mul_right_comm (2 * _) _ (exp _), mul_assoc (2:ℝ), ← Real.exp_add, h]
      ring

end Scales.Convolution
