import DEntCut

/-!
# Simultaneous estimates over all label pairs
-/

noncomputable section
namespace Scales.Double.Entropy
open Finset Scales.Upper.Fourier
open scoped ComplexConjugate

variable {p : ℕ} [NeZero p] {A B : Type} [Fintype A] [Fintype B]
local notation "F" => ZMod p
variable {μ : ZMod p × A → ℝ} {j : ℕ}
open scoped Classical BigOperators

variable {P Q : (ZMod p × A) × B → ℝ} {K : ZMod p → ℝ}

theorem flag_mass (a : F → A) :
    ∑ i, ∑ r, ‖fourier (flag a i) r‖^2 = 1 := by
  simp only [fourier, parseval, ← expect_sum_comm]
  simp [flag]

omit [Fintype A] in
theorem flag_one (a : F → A) (i : A) : ∑ r, ‖fourier (flag a i) r‖^2 ≤ 1^2 := by
  rw [one_pow]
  apply Scales.Upper.Fourier.mass
  intro x
  simp [flag]
  split <;> simp

theorem mass_sum (a : F → A) (b : F → B) {E : ℝ}
    (ha : (Fintype.card A : ℝ) ≤ E) (hb : (Fintype.card B : ℝ) ≤ E) :
    ∑ i, ∑ k, massFG (flag a i) (flag b k) ≤ E := by
  have h (i : A) (k : B) :
      massFG (flag a i) (flag b k) ≤ ((∑ r, ‖fourier (flag a i) r‖^2) +
        (∑ r, ‖fourier (flag b k) r‖^2))/2 := by
    rw [← sum_add_distrib, sum_over]
    apply sum_le_sum
    intro r _
    nlinarith [sq_nonneg (‖fourier (flag a i) r‖ - ‖fourier (flag b k) r‖)]
  apply (sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun k _ => h i k))).trans
  simp only [← sum_over, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    flag_mass]
  linarith

def coefficients (a : F → A) (b : F → B) (m n : ℕ) (δ : ℝ) (i : A) (k : B) :=
  cut (smooth (mark a) m) (kernel (mark a) m) n δ (flag a i) (flag b k)

def approx (a : F → A) (b : F → B) (m n : ℕ) (δ : ℝ) (i : A) (k : B) (x : F) :=
  (series (coefficients a b m n δ i k) x).re

omit [Fintype B] in
theorem coeff_approx (a : F → A) (b : F → B) (m n : ℕ) (δ : ℝ) (i : A) (k : B) :
    fourier (approx a b m n δ i k) = coefficients a b m n δ i k := by
  simp only [fourier, approx, coefficients, series_cut_real, coeff_series]

theorem approx_mass (a : F → A) (b : F → B) {m : ℕ} (hm : 0 < m) (n : ℕ)
    (δ : ℝ) {E : ℝ} (ha : (Fintype.card A : ℝ) ≤ E) (hb : (Fintype.card B : ℝ) ≤ E) :
    ∑ i, ∑ k, ∑ r, ‖fourier (approx a b m n δ i k) r‖ ≤ E := by
  simp_rw [coeff_approx]
  exact (sum_le_sum (fun i _ => sum_le_sum (fun k _ =>
    cut_le (smooth_law (mark_law a) hm) _ n δ (flag a i) (flag b k)))).trans (mass_sum a b ha hb)

theorem approx_error (a : F → A) (b : F → B) {m : ℕ} (hm : 0 < m) (n : ℕ)
    {δ E M : ℝ} (hδ : 0 ≤ δ) (ha : (Fintype.card A : ℝ) ≤ E)
    (hb : (Fintype.card B : ℝ) ≤ E) (hM : Real.log (Fintype.card B) ≤ M) :
    (𝔼 x, ∑ i, ∑ k, |conditional a b i k x - approx a b m n δ i k x|) ≤
      n * (2 * Real.sqrt (M / (2*m))) + ((1/2:ℝ)^n * E + E^2 * δ) := by
  let t := array (iterateConv (smooth (mark a) m) (joint (mark a) (mark b)) n)
  have he (i : A) (k : B) :
      (𝔼 x, |t i k x - approx a b m n δ i k x|) ≤
      (1/2:ℝ)^n * massFG (flag a i) (flag b k) + δ := by
    have ht (r : F) :
        fourier (t i k) r = raw (smooth (mark a) m) n (flag a i) (flag b k) r := by
      rw [raw, ← slice_mark a, ← slice_mark b]
      exact fourier_iterate _ _ _ _ _ _ _
    simpa only [mul_one, approx, coefficients] using cut_error (smooth_law (mark_law a) hm)
      (smooth_mult (mark_law a) hm) n hδ (flag a i) (flag b k) (t i k)
      ht zero_le_one (flag_one b k)
  have htotal : (𝔼 x, ∑ i, ∑ k, |t i k x - approx a b m n δ i k x|) ≤
      (1/2:ℝ)^n * E + E^2 * δ := by
    simp only [expect_sum_comm]
    apply (sum_le_sum (fun i _ => sum_le_sum (fun k _ => he i k))).trans
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_left_comm (Fintype.card B:ℝ), ← mul_assoc (Fintype.card A:ℝ), sq E]
    exact add_le_add (mul_le_mul_of_nonneg_left (mass_sum a b ha hb) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul ha hb (Nat.cast_nonneg _)
        ((Nat.cast_nonneg _).trans ha)) hδ)
  apply le_trans _ (add_le_add (array_smooth a b hm hM n) htotal)
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro x _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _

omit [Fintype B] in
theorem approx_support (a : F → A) (b : F → B) (m n : ℕ) (δ : ℝ)
    (i : A) (k : B) (r : F) (h : fourier (approx a b m n δ i k) r ≠ 0) :
    1/2 ≤ ‖mult (kernel (mark a) m) r‖ ∧ δ ≤ ‖fourier (flag a i) r‖ := by
  rw [coeff_approx, coefficients, cut] at h
  exact of_not_not fun hn => h (ite_eq_right hn)

#print axioms approx_error
#print axioms approx_mass
#print axioms approx_support

end Scales.Double.Entropy
