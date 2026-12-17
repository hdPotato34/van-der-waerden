import DEntArray

/-!
# Fourier analysis of the joint array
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

def sliceD (μ : F × A → ℝ) (i : A) (x : F) : ℝ := p * μ (x,i)

def fourier (f : F → ℝ) := coeff (fun x => (f x : ℂ))

def prodConv (f g : F → ℝ) (x : F) : ℝ := 𝔼 v, f (x-v) * g v

omit [Fintype A] in
theorem slice_mark (a : F → A) (i : A) : sliceD (mark a) i = flag a i := by
  funext x
  simp [sliceD, mark, flag, mul_ite, NeZero.ne (p:ℝ)]

omit [Fintype A] [Fintype B] in
theorem array_prod (μ : F × A → ℝ) (ν : F × B → ℝ) (i : A) (k : B) :
    array (joint μ ν) i k = prodConv (sliceD μ i) (sliceD ν k) := by
  funext x
  rw [array, joint, prodConv, Fintype.expect_eq_sum_div_card, ZMod.card, sum_over, mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [sliceD, draw]
  field_simp

theorem fourier_prod (f g : F → ℝ) (r : F) :
    fourier (prodConv f g) r = fourier f r * fourier g r := by
  simp only [fourier, coeff, prodConv, Complex.ofReal_expect, Complex.ofReal_mul, expect_mul]
  conv_rhs => rw [← expect_mul, mul_expect]
  rw [expect_comm]
  apply expect_congr rfl
  intro v _
  rw [expect_mul]
  apply Fintype.expect_equiv (Equiv.subRight v)
  intro x
  change (f (x-v) : ℂ) * g v * conj (χ (r*x)) =
    f (x-v) * conj (χ (r*(x-v))) * (g v * conj (χ (r*v)))
  rw [show r*x = r*(x-v) + r*v by ring, χ_add, map_mul]
  ring

omit [Fintype A] [Fintype B] in
theorem fourier_conv (K : F → ℝ) (P : (F × A) × B → ℝ) (i : A) (k : B) (r : F) :
    fourier (array (conv K P) i k) r = mult K r * fourier (array P i k) r := by
  simp only [fourier, coeff, array, conv, mult, mul_sum, Complex.ofReal_mul,
    Complex.ofReal_sum, sum_mul, expect_sum_comm]
  apply sum_congr rfl
  intro d _
  rw [mul_expect]
  apply Fintype.expect_equiv (Equiv.subRight d)
  intro x
  simp only [Equiv.subRight_apply]
  rw [show r*x = r*(x-d) + r*d by ring, χ_add, map_mul]
  ring

omit [Fintype A] [Fintype B] in
theorem fourier_iterate (K : F → ℝ) (μ : F × A → ℝ) (ν : F × B → ℝ)
    (n : ℕ) (i : A) (k : B) (r : F) :
    fourier (array (iterateConv K (joint μ ν) n) i k) r =
      mult K r ^ n * (fourier (sliceD μ i) r * fourier (sliceD ν k) r) := by
  induction n with
  | zero => rw [iterateConv, array_prod, fourier_prod, pow_zero, one_mul]
  | succ n ih => rw [iterateConv, fourier_conv, ih, pow_succ']; ring

def series (c : F → ℂ) (x : F) := ∑ r, c r * χ (r*x)

theorem coeff_series (c : F → ℂ) : coeff (series c) = c := by
  funext r
  rw [coeff, Fintype.expect_eq_sum_div_card, ZMod.card]
  simp only [series, sum_mul, mul_assoc, conj_χ, ← χ_add, ← sub_eq_add_neg, ← sub_mul,
    mul_comm (_ - _) (_ : F)]
  rw [sum_comm]
  simp [← mul_sum, orthogonality, sub_eq_zero, mul_ite, NeZero.ne (p:ℂ)]

theorem series_l2 (c : F → ℂ) :
    (𝔼 x, ‖series c x‖^2) = ∑ r, ‖c r‖^2 := by
  rw [← parseval, coeff_series]

theorem series_l1 (c : F → ℂ) (x : F) : ‖series c x‖ ≤ ∑ r, ‖c r‖ := by
  apply (norm_sum_le _ _).trans
  simp

end Scales.Double.Entropy
