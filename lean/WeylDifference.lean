import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-step differencing estimate and the affine geometric sum bound.
We keep only nonnegative shifts and allow the final segment to be shorter
than the reference length. All segments start at 1. -/

noncomputable section
namespace Scales.Upper.Weyl
open Finset
open scoped Real ComplexConjugate

def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2*π*x : ℝ) : ℂ))

def expSum (P : ℕ → ℝ) (N : ℕ) : ℂ := ∑ n ∈ range N, phase (P (n+1))

def diff (P : ℕ → ℝ) (h n : ℕ) := P (n+h) - P n

@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase, mul_add, Complex.ofReal_add, Complex.exp_add]

theorem phase_sub (x y : ℝ) : phase (x-y) = phase x * conj (phase y) := by
  apply mul_right_cancel₀ (show phase y ≠ 0 from Complex.exp_ne_zero _)
  rw [← phase_add, sub_add_cancel, mul_assoc, mul_comm (conj _), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, norm_phase]
  simp

theorem norm_expSum (P : ℕ → ℝ) (N : ℕ) : ‖expSum P N‖ ≤ N := by
  unfold expSum
  exact (norm_sum_le _ _).trans (by simp)

private theorem chord (x : ℝ) : 4 * |x - round x| ≤ ‖phase x - 1‖ := by
  let y := x - round x
  have h0 : 0 ≤ 2*|y| := by positivity
  have h1 : 2*|y| ≤ 1 := by unfold y; linarith [abs_sub_round x]
  have hs : 2*|y| ≤ Real.sin (π*|y|) := by
    have hh := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, Real.pi_pos.le⟩
      ⟨Real.pi_div_two_pos.le, half_le_self Real.pi_pos.le⟩ (sub_nonneg.mpr h1) h0
      (sub_add_cancel _ _)
    simpa [smul_eq_mul, show 2 * |y| * (π / 2) = π * |y| by ring] using hh
  have hb : 2*|y| ≤ |Real.sin (π*y)| := by
    apply hs.trans
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
      exact le_abs_self _
    · rw [abs_of_nonpos h, mul_neg, Real.sin_neg]
      exact neg_le_abs _
  have he : phase x = Complex.exp (Complex.I * ((2*π*y : ℝ) : ℂ)) := by
    rw [phase, show Complex.I * ((2*π*x : ℝ) : ℂ) =
        Complex.I * ((2*π*y : ℝ) : ℂ) + round x * (2*π*Complex.I) by unfold y; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2*π*y/2 = π*y by ring, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  change 4 * |y| ≤ _
  linarith

theorem affine {P : ℕ → ℝ} {θ : ℝ} (hs : ∀ n, P (n+1) = P n + θ) (N : ℕ) :
    |θ - round θ| * ‖expSum P N‖ ≤ 1 := by
  have he : (phase θ - 1) * expSum P N = phase (P (N+1)) - phase (P 1) := by
    unfold expSum
    rw [mul_sum, ← sum_range_sub (fun i => phase (P (i+1))) N]
    apply sum_congr rfl
    intro n _
    rw [hs (n+1), phase_add]
    ring
  have hu := norm_sub_le (phase (P (N+1))) (phase (P 1))
  rw [← he, norm_mul, norm_phase, norm_phase] at hu
  linarith only [hu, mul_le_mul_of_nonneg_right (chord θ) (norm_nonneg (expSum P N))]

private def tri (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ h ∈ range N, ∑ n ∈ range (N-h), f (n+h) * conj (f n)

private theorem tri_succ (f : ℕ → ℂ) (N : ℕ) :
    tri f (N+1) = tri f N + f N * conj (∑ n ∈ range (N+1), f n) := by
  have hrow (h : ℕ) (hh : h ∈ range (N+1)) :
      (∑ n ∈ range (N+1-h), f (n+h)*conj (f n)) =
        (∑ n ∈ range (N-h), f (n+h)*conj (f n)) + f N * conj (f (N-h)) := by
    have hl : h ≤ N := Nat.le_of_lt_succ (mem_range.mp hh)
    rw [show N+1-h = N-h+1 by omega, sum_range_succ, Nat.sub_add_cancel hl]
  unfold tri
  rw [sum_congr rfl hrow, sum_add_distrib, ← mul_sum, ← map_sum,
    show (∑ h ∈ range (N+1), f (N-h)) = ∑ h ∈ range (N+1), f h from
      sum_range_reflect f (N+1)]
  rw [sum_range_succ]
  simp

private theorem tri_identity (f : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ range N, f n) * conj (∑ n ∈ range N, f n) +
      (∑ n ∈ range N, f n * conj (f n)) = tri f N + conj (tri f N) := by
  induction N with
  | zero => simp [tri]
  | succ N ih =>
    rw [tri_succ, map_add, map_mul, starRingEnd_self_apply, add_add_add_comm (tri f N),
      ← ih, sum_range_succ, sum_range_succ, map_add]
    ring

theorem difference (P : ℕ → ℝ) (N : ℕ) :
    ‖expSum P N‖^2 ≤ 2 * ∑ h ∈ range N, ‖expSum (diff P h) (N-h)‖ := by
  let f := fun n => phase (P (n+1))
  have ht : tri f N = ∑ h ∈ range N, expSum (diff P h) (N-h) := by
    unfold tri expSum
    apply sum_congr rfl
    intro h _
    apply sum_congr rfl
    intro n _
    simp only [diff, f, phase_sub, show n+h+1 = n+1+h by omega]
  have hi := congrArg Complex.re (tri_identity f N)
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.add_re, Complex.ofReal_re,
    Complex.conj_re, Complex.re_sum] at hi
  have h0 : 0 ≤ ∑ n ∈ range N, ‖f n‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hh := Complex.re_le_norm (tri f N)
  rw [ht] at hh hi
  change ‖∑ n ∈ range N, f n‖^2 ≤ _
  linarith only [hi, h0, hh.trans (norm_sum_le _ _)]

/-- At least δ²M/4 shifts have an exponential sum of size δ²M/4. -/
theorem many_shifts {P : ℕ → ℝ} {N M : ℕ} {δ : ℝ} (hN : N ≤ M) (hM : 0 < M)
    (hd : 0 < δ) (hs : δ*M ≤ ‖expSum P N‖) :
    (δ^2/4)*M ≤ (((range N).filter (fun h => (δ^2/4)*M ≤ ‖expSum (diff P h) (N-h)‖)).card : ℝ) := by
  let f := fun h => ‖expSum (diff P h) (N-h)‖
  let D := (δ^2/4)*M
  let T := (range N).filter (fun h => D ≤ f h)
  have hu : ∑ h ∈ range N, f h ≤ T.card * (M : ℝ) + M * D := calc
    _ ≤ ∑ h ∈ range N, ((if D ≤ f h then (M : ℝ) else 0) + D) := by
      apply sum_le_sum
      intro h _
      split
      next =>
        have hb : f h ≤ M := (norm_expSum _ _).trans (by exact_mod_cast (Nat.sub_le N h).trans hN)
        exact hb.trans (le_add_of_nonneg_right (by unfold D; positivity))
      next h' => simpa using (le_of_not_ge h')
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_range]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hN)
        (by unfold D; positivity))
  have hl := (pow_le_pow_left₀ (by positivity) hs 2).trans (difference P N)
  change D ≤ (T.card : ℝ)
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < M by positivity)
  unfold D at hu ⊢
  unfold f at hu
  linarith only [hl, hu]

#print axioms affine
#print axioms difference
#print axioms many_shifts

end Scales.Upper.Weyl
