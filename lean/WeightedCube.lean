import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing a weight in the cube average

The auxiliary variable a may encode all horizontal shifts. The arguments
use uniform averages, with no restriction on the test function g. The
ordinary mixed cube estimate after adding the extra shift is an input.
-/

noncomputable section
namespace Scales.Upper.WeightedCube
open Finset
open scoped ComplexConjugate

variable {I G : Type} [Fintype I] [Fintype G]

def avg (f : I → ℂ) : ℂ := (∑ i, f i) / Fintype.card I

theorem avg_mul (c : ℂ) (f : I → ℂ) :
    avg (fun i => c * f i) = c * avg f := by
  unfold avg
  rw [← mul_sum, mul_div_assoc]

theorem avg_conj (f : I → ℂ) : conj (avg f) = avg (fun i => conj (f i)) := by
  simp only [avg, map_div₀, map_sum, map_natCast]

theorem avg_swap (f : I → G → ℂ) :
    avg (fun i => avg (f i)) = avg (fun t => avg (fun i => f i t)) := by
  unfold avg
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  ring

/-- Cauchy--Schwarz for a weighted normalized sum. -/
theorem weighted_cs [Nonempty I] (w u : I → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖avg (fun i => w i * u i)‖ ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) / Fintype.card I := by
  have hi : 0 < (Fintype.card I : ℝ) := by positivity
  have hs : ‖∑ i, w i * u i‖ ≤ ∑ i, ‖u i‖ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw i)
  have hc : (∑ i, ‖u i‖)^2 ≤ (Fintype.card I : ℝ) * (∑ i, ‖u i‖^2) := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => ‖u i‖)
  unfold avg
  rw [norm_div, Complex.norm_natCast, div_pow, div_le_div_iff₀ (pow_pos hi _) hi]
  calc
    _ ≤ ((Fintype.card I : ℝ) * (∑ i, ‖u i‖^2)) * Fintype.card I :=
      mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hs _).trans hc) hi.le
    _ = _ := by ring

variable [AddCommGroup G]

/-- The second base point can be written as t + z for uniform z. -/
theorem shift_square (u : G → ℂ) :
    avg (fun t => avg (fun z => u t * conj (u (t+z)))) = avg u * conj (avg u) := by
  have ht (t : G) : avg (fun z => u (t+z)) = avg u := by
    let e : G ≃ G := ⟨(t + ·), (· - t), fun z => add_sub_cancel_left _ _,
      fun z => by change t + (z - t) = z; rw [add_comm, sub_add_cancel]⟩
    unfold avg
    rw [show (∑ z, u (t+z)) = ∑ z, u z from Equiv.sum_comp e u]
  calc
    _ = avg (fun t => conj (avg u) * u t) := by
      congr 1
      funext t
      rw [avg_mul, ← avg_conj (fun z => u (t+z)), ht t, mul_comm]
    _ = _ := by rw [avg_mul, mul_comm]

def mixed (g : G → ℂ) (F : I → G → ℂ) : ℂ :=
  avg fun a => avg fun t => avg fun z =>
    (g t * F a t) * conj (g (t+z) * F a (t+z))

theorem mixed_re (g : G → ℂ) (F : I → G → ℂ) :
    (mixed g F).re =
      (∑ a, ‖avg (fun t => g t * F a t)‖^2) / Fintype.card I := by
  have he : mixed g F = avg (fun a =>
      avg (fun t => g t * F a t) * conj (avg (fun t => g t * F a t))) := by
    unfold mixed
    congr 1
    funext a
    exact shift_square (fun t => g t * F a t)
  rw [he]
  simp only [avg, Complex.div_natCast_re, Complex.re_sum, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The weighted estimate follows from the unweighted mixed cube bound. -/
theorem descend [Nonempty I] (w : I → ℂ) (g : G → ℂ) (F : I → G → ℂ)
    (hw : ∀ a, ‖w a‖ ≤ 1) {M : ℝ} (hM : 0 ≤ M) (hcube : (mixed g F).re ≤ M^2) :
    ‖avg (fun a => avg (fun t => w a * g t * F a t))‖ ≤ M := by
  rw [mixed_re] at hcube
  have h := (weighted_cs w (fun a => avg (fun t => g t * F a t)) hw).trans hcube
  have he : avg (fun a => avg (fun t => w a * g t * F a t)) =
      avg (fun a => w a * avg (fun t => g t * F a t)) := by
    congr 1
    funext a
    simp only [mul_assoc]
    exact avg_mul _ _
  rw [he]
  exact le_of_sq_le_sq h hM

/-- Pairing with a scaled average, in the conjugation convention used
for dual functions. The scalar can be the inverse density of a box. -/
theorem scaled_pairing [Nonempty I] (w : I → ℂ) (g : G → ℂ) (F : I → G → ℂ)
    (hw : ∀ a, ‖w a‖ ≤ 1) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hcube : (mixed g (fun a t => conj (F a t))).re ≤ M^2) :
    let B := fun t => (c:ℂ) * avg (fun a => w a * F a t)
    ‖avg (fun t => g t * conj (B t))‖ ≤ c * M := by
  have hd := descend (fun a => conj (w a)) g (fun a t => conj (F a t))
    (fun a => by simpa using hw a) hM hcube
  dsimp only
  have he : avg (fun t => g t * conj ((c:ℂ) * avg (fun a => w a * F a t))) =
      (c:ℂ) * avg (fun a => avg (fun t => conj (w a) * g t * conj (F a t))) := by
    rw [avg_swap (fun a t => conj (w a) * g t * conj (F a t)), ← avg_mul]
    congr 1
    funext t
    rw [map_mul, Complex.conj_ofReal, avg_conj, ← avg_mul, ← avg_mul, ← avg_mul]
    congr 1
    funext a
    rw [map_mul]
    ring
  rw [he, norm_mul, Complex.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hd hc

#print axioms weighted_cs
#print axioms shift_square
#print axioms mixed_re
#print axioms descend
#print axioms scaled_pairing

end Scales.Upper.WeightedCube
