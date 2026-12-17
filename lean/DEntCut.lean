import DEntFourier

/-!
# Fourier truncation

Discard first the frequencies with small multiplier, then those having
small left coefficient. These two losses use different norms.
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

def raw (K : F → ℝ) (n : ℕ) (f g : F → ℝ) (r : F) :=
  mult K r ^ n * (fourier f r * fourier g r)

def cut (K D : F → ℝ) (n : ℕ) (δ : ℝ) (f g : F → ℝ) (r : F) :=
  if 1/2 ≤ ‖mult D r‖ ∧ δ ≤ ‖fourier f r‖ then raw K n f g r else 0

def tailK (K D : F → ℝ) (n : ℕ) (f g : F → ℝ) (r : F) :=
  if 1/2 ≤ ‖mult D r‖ then 0 else raw K n f g r

def tailF (K D : F → ℝ) (n : ℕ) (δ : ℝ) (f g : F → ℝ) (r : F) :=
  if 1/2 ≤ ‖mult D r‖ ∧ ¬ δ ≤ ‖fourier f r‖ then raw K n f g r else 0

variable {D : ZMod p → ℝ} {δ : ℝ}

theorem mult_neg (K : F → ℝ) (r : F) : mult K (-r) = conj (mult K r) := by
  simp [mult, map_sum, map_mul, neg_mul, conj_χ]

theorem fourier_neg (f : F → ℝ) (r : F) : fourier f (-r) = conj (fourier f r) := by
  simp [fourier, coeff, Fintype.expect_eq_sum_div_card, map_sum, map_mul, neg_mul, conj_χ]

theorem cut_neg (K D : F → ℝ) (n : ℕ) (δ : ℝ) (f g : F → ℝ) (r : F) :
    cut K D n δ f g (-r) = conj (cut K D n δ f g r) := by
  simp [cut, raw, mult_neg, fourier_neg, apply_ite (starRingEnd ℂ)]

theorem series_cut_real (K D : F → ℝ) (n : ℕ) (δ : ℝ) (f g : F → ℝ) (x : F) :
    ((series (cut K D n δ f g) x).re : ℂ) = series (cut K D n δ f g) x := by
  let c := cut K D n δ f g
  have he : conj (series c x) = series c x := by
    rw [series, map_sum]
    apply Fintype.sum_equiv (Equiv.neg F)
    intro r
    change conj (c r * χ (r*x)) = c (-r) * χ (-r*x)
    unfold c
    rw [map_mul, conj_χ, neg_mul, cut_neg]
  rw [← Complex.conj_eq_iff_re]
  exact he

def massFG (f g : F → ℝ) := ∑ r, ‖fourier f r‖ * ‖fourier g r‖

theorem cut_le (hK : Law K) (D : F → ℝ) (n : ℕ) (δ : ℝ) (f g : F → ℝ) :
    ∑ r, ‖cut K D n δ f g r‖ ≤ massFG f g := by
  apply sum_le_sum
  intro r _
  unfold cut
  split
  · rw [raw, norm_mul, norm_pow, norm_mul]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (norm_mult hK r))
  · rw [norm_zero]; positivity

theorem tailK_le (hd : ∀ r, ‖mult K r‖ ≤ ‖mult D r‖)
    (n : ℕ) (f g : F → ℝ) (x : F) :
    ‖series (tailK K D n f g) x‖ ≤ (1/2:ℝ)^n * massFG f g := by
  apply (series_l1 _ _).trans
  rw [massFG, mul_sum]
  apply sum_le_sum
  intro r _
  unfold tailK
  split
  · rw [norm_zero]; positivity
  · next h =>
      rw [raw, norm_mul, norm_pow, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) ((hd r).trans (le_of_not_ge h)) _) (by positivity)

theorem tailF_le (hK : Law K) (D : F → ℝ) (n : ℕ) (hδ : 0 ≤ δ) (f g : F → ℝ)
    {C : ℝ} (hc : 0 ≤ C) (hg : ∑ r, ‖fourier g r‖^2 ≤ C^2) :
    (𝔼 x, ‖series (tailF K D n δ f g) x‖) ≤ δ*C := by
  let c := tailF K D n δ f g
  have h (r : F) : ‖c r‖ ≤ δ * ‖fourier g r‖ := by
    unfold c tailF
    split
    · next he =>
      rw [raw, norm_mul, norm_pow, norm_mul]
      exact (mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (norm_nonneg _) (norm_mult hK r))).trans
          (mul_le_mul_of_nonneg_right (le_of_not_ge he.2) (norm_nonneg _))
    · rw [norm_zero]; positivity
  have hcs : (𝔼 x, ‖series c x‖)^2 ≤ 𝔼 x, ‖series c x‖^2 := by
    simpa using expect_mul_sq_le_sq_mul_sq univ (fun _ : F => (1:ℝ))
      (fun x => ‖series c x‖)
  apply le_of_sq_le_sq _ (by positivity)
  rw [series_l2] at hcs
  apply hcs.trans
  apply (sum_le_sum (s := univ) (fun r _ => pow_le_pow_left₀ (norm_nonneg _) (h r) 2)).trans
  simp only [mul_pow, ← mul_sum]
  exact mul_le_mul_of_nonneg_left hg (sq_nonneg _)

theorem cut_error (hK : Law K) (hd : ∀ r, ‖mult K r‖ ≤ ‖mult D r‖)
    (n : ℕ) (hδ : 0 ≤ δ) (f g t : F → ℝ)
    (ht : ∀ r, fourier t r = raw K n f g r)
    {C : ℝ} (hc : 0 ≤ C) (hg : ∑ r, ‖fourier g r‖^2 ≤ C^2) :
    (𝔼 x, |t x - (series (cut K D n δ f g) x).re|) ≤ (1/2:ℝ)^n * massFG f g + δ*C := by
  have he (r : F) : fourier t r - cut K D n δ f g r =
      tailK K D n f g r + tailF K D n δ f g r := by
    rw [ht]
    by_cases h₁ : 1/2 ≤ ‖mult D r‖ <;> by_cases h₂ : δ ≤ ‖fourier f r‖ <;>
      simp [cut, tailK, tailF, -one_div, h₁, h₂]
  have hh (x : F) : |t x - (series (cut K D n δ f g) x).re| ≤
      (1/2:ℝ)^n * massFG f g + ‖series (tailF K D n δ f g) x‖ := by
    have hs : (t x : ℂ) - series (cut K D n δ f g) x =
        series (tailK K D n f g) x + series (tailF K D n δ f g) x := by
      rw [inversion (fun y => (t y : ℂ)) x]
      simp only [series, ← sum_sub_distrib, ← sum_add_distrib, ← sub_mul, ← add_mul]
      exact sum_congr rfl fun r _ => congrArg (fun z => z * χ (r*x)) (he r)
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, series_cut_real, hs]
    exact (norm_add_le _ _).trans (add_le_add (tailK_le hd n f g x) le_rfl)
  apply (expect_le_expect (s := univ) (fun x _ => hh x)).trans
  rw [expect_add_distrib, Fintype.expect_const]
  exact add_le_add le_rfl (tailF_le hK D n hδ f g hc hg)

end Scales.Double.Entropy
