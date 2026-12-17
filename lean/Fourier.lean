import Mixed
import Frozen
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Normalized Fourier analysis of the mixed order-two dual function. -/

noncomputable section
namespace Scales.Upper.Fourier
open Finset
open scoped BigOperators ComplexConjugate Real

variable {p : ℕ} [NeZero p]

/-- The standard positive character of the cyclic group. -/
def χ (t : ZMod p) : ℂ := Complex.exp (2 * π * Complex.I * t.val / p)

def coeff (f : ZMod p → ℂ) (r : ZMod p) : ℂ := 𝔼 x, f x * conj (χ (r*x))

def large (f : ZMod p → ℂ) (γ : ℝ) : Finset (ZMod p) :=
  univ.filter (fun r => γ ≤ ‖coeff f r‖)

def mixed (A B C : ZMod p → ℂ) (x : ZMod p) : ℂ :=
  𝔼 u, 𝔼 v, A (x+u) * B (x+v) * conj (C (x+u+v))

omit [NeZero p] in
@[simp] theorem χ_zero : χ (0 : ZMod p) = 1 := by simp [χ]

theorem χ_add (x y : ZMod p) : χ (x+y) = χ x * χ y := by
  unfold χ
  rw [← Complex.exp_add, ← add_div, ← mul_add, ← Nat.cast_add]
  rcases lt_or_ge (x.val + y.val) p with h | h
  · rw [ZMod.val_add_of_lt h]
  · rw [ZMod.val_add_val_of_le h, Nat.cast_add, mul_add, add_div,
      mul_div_cancel_right₀ _ (NeZero.ne (p : ℂ)), Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]

omit [NeZero p] in
@[simp] theorem norm_χ (t : ZMod p) : ‖χ t‖ = 1 := by
  rw [χ, show 2 * (π : ℂ) * Complex.I * t.val / p =
      Complex.I * ((2 * π * t.val / p : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_exp_I_mul_ofReal _

theorem conj_χ (t : ZMod p) : conj (χ t) = χ (-t) := by
  apply mul_left_cancel₀ (show χ t ≠ 0 from Complex.exp_ne_zero _)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_χ, ← χ_add, add_neg_cancel, χ_zero]
  simp

theorem orthogonality (t : ZMod p) :
    ∑ r : ZMod p, χ (r*t) = if t = 0 then (p : ℂ) else 0 := by
  split
  next h => simp [h, ZMod.card]
  next h =>
    have hn : χ t ≠ 1 := by
      rw [χ, ne_eq, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (NeZero.ne p)]
      intro hd
      exact h ((ZMod.val_eq_zero t).mp (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt t)))
    have he : (∑ r : ZMod p, χ (r*t)) * χ t = ∑ r : ZMod p, χ (r*t) := by
      rw [sum_mul]
      exact Fintype.sum_equiv (Equiv.addRight 1) _ _
        (fun r => by simp [add_mul, χ_add])
    exact (mul_eq_zero.mp (show (∑ r : ZMod p, χ (r*t)) * (χ t - 1) = 0 by
      rw [mul_sub, he, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr hn)

theorem inversion (f : ZMod p → ℂ) (x : ZMod p) :
    f x = ∑ r, coeff f r * χ (r*x) := by
  simp only [coeff, expect_mul, ← expect_sum_comm]
  simp only [mul_assoc, conj_χ, ← χ_add, neg_add_eq_sub, ← mul_sub, ← mul_sum,
    orthogonality, sub_eq_zero]
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  simp [mul_ite, NeZero.ne (p : ℂ)]

theorem pairing (f g : ZMod p → ℂ) :
    (𝔼 x, f x * conj (g x)) = ∑ r, coeff f r * conj (coeff g r) := by
  simp_rw [inversion g, map_sum, mul_sum, expect_sum_comm]
  apply sum_congr rfl
  intro r _
  unfold coeff
  rw [expect_mul]
  apply expect_congr rfl
  intro x _
  rw [map_mul]
  ring

theorem parseval (f : ZMod p → ℂ) :
    ∑ r, ‖coeff f r‖^2 = 𝔼 x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum,
    Complex.ofReal_expect] using (pairing f f).symm

theorem mass {f : ZMod p → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∑ r, ‖coeff f r‖^2 ≤ 1 := by
  rw [parseval]
  exact expect_le univ_nonempty fun x _ => pow_le_one₀ (norm_nonneg _) (hf x)

theorem card_large {f : ZMod p → ℂ} {γ : ℝ} (hf : ∀ x, ‖f x‖ ≤ 1) (hγ : 0 < γ) :
    ((large f γ).card : ℝ) ≤ 1 / γ^2 := by
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _r ∈ large f γ, γ^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ large f γ, ‖coeff f r‖^2 :=
      sum_le_sum fun _ hr => pow_le_pow_left₀ hγ.le (mem_filter.mp hr).2 _
    _ ≤ ∑ r, ‖coeff f r‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ 1 := mass hf

/-- Only C needs to be expanded. Translating both averaging variables
then separates the two normalized coefficients of A and B. -/
theorem disintegration (A B C : ZMod p → ℂ) (x : ZMod p) :
    mixed A B C x = ∑ r, coeff A r * coeff B r * conj (coeff C r) * χ (r*x) := by
  have he : mixed A B C x = 𝔼 y, 𝔼 z, A y * B z * conj (C (y+z-x)) := by
    unfold mixed
    apply Fintype.expect_equiv (Equiv.addLeft x)
    intro u
    apply Fintype.expect_equiv (Equiv.addLeft x)
    intro v
    change _ = A (x+u) * B (x+v) * conj (C (x + u + (x + v) - x))
    rw [show x + u + (x + v) - x = x + u + v by abel]
  rw [he]
  simp_rw [inversion C, map_sum, mul_sum, expect_sum_comm]
  apply sum_congr rfl
  intro r _
  conv_rhs =>
    lhs
    lhs
    unfold coeff
    rw [Fintype.expect_mul_expect]
  simp only [expect_mul]
  apply expect_congr rfl
  intro y _
  apply expect_congr rfl
  intro z _
  rw [map_mul, conj_χ, conj_χ, conj_χ,
    show -(r * (y + z - x)) = -(r*y) + -(r*z) + r*x by ring, χ_add, χ_add]
  ring

variable {A B C : ZMod p → ℂ} {γ η ζ : ℝ}

theorem mass_on (hA : ∀ x, ‖A x‖ ≤ 1) (S : Finset (ZMod p)) :
    ∑ r ∈ S, ‖coeff A r‖^2 ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)).trans (mass hA)

theorem coeff_mass (hA : ∀ x, ‖A x‖ ≤ 1) (hB : ∀ x, ‖B x‖ ≤ 1) :
    ∑ r, ‖coeff A r‖ * ‖coeff B r‖ ≤ 1 :=
  Mixed.coeff_mass (mass hA) (mass hB)

/-- The two discarded tails each cost γ. The phase error on the large
frequencies enters only once, independently of their number. -/
theorem freeze (hA : ∀ x, ‖A x‖ ≤ 1) (hB : ∀ x, ‖B x‖ ≤ 1) (hC : ∀ x, ‖C x‖ ≤ 1)
    (hγ : 0 ≤ γ) (hη : 0 ≤ η) (x y : ZMod p)
    (hd : ∀ r ∈ large C γ, ‖χ (r*x) - χ (r*y)‖ ≤ η) :
    ‖mixed A B C x - mixed A B C y‖ ≤ 2*γ + η := by
  let T := univ.filter (fun r => ¬ γ ≤ ‖coeff C r‖)
  let F := fun S z => Mixed.cubic S (coeff A) (coeff B) (coeff C) (fun r => χ (r*z))
  have split_sum (z : ZMod p) : mixed A B C z = F (large C γ) z + F T z := by
    rw [disintegration]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have ht (z : ZMod p) : ‖F T z‖ ≤ γ :=
    Mixed.tail (mass_on hA T) (mass_on hB T) hγ
      (fun _ hr => le_of_not_ge (mem_filter.mp hr).2) (fun _ _ => (norm_χ _).le)
  have hd' : ‖F (large C γ) x - F (large C γ) y‖ ≤ η :=
    (Mixed.freeze (mass_on hA _) (mass_on hB _)
      (fun r _ => Frozen.amplitude_le (mass hC) r (mem_univ _)) hη
      (fun _ _ => (norm_χ _).le) (fun _ _ => (norm_χ _).le) hd).2.2
  rw [split_sum, split_sum, add_sub_add_comm, add_comm (2*γ), two_mul]
  exact (norm_add_le _ _).trans (add_le_add hd' ((norm_sub_le _ _).trans
    (add_le_add (ht x) (ht y))))

private theorem chord (x : ℝ) : ‖Complex.exp (Complex.I * x) - 1‖ ≤ |x| := by
  have hs : |Real.sin (x/2)| ≤ |x| / 2 := by
    simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.sin) (f' := Real.cos) (x := 0) (y := x/2)
      (fun u _ => (Real.hasDerivAt_sin u).hasDerivWithinAt)
      (fun u _ => by simpa using Real.abs_cos_le_one u)
      convex_univ (Set.mem_univ _) (Set.mem_univ _) (C := 1)
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
  linarith

omit [NeZero p] in
/-- A witness to distance from the nearest integer gives a phase bound. -/
theorem phase_bound (t : ZMod p) (a : ℤ) :
    ‖χ t - 1‖ ≤ 2*π * |(t.val : ℝ)/p - a| := by
  let u := 2*π * ((t.val : ℝ)/p - a)
  have he : χ t = Complex.exp (Complex.I * u) := by
    rw [χ, show 2 * (π : ℂ) * Complex.I * t.val / p =
        Complex.I * u + a * (2 * π * Complex.I) by unfold u; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [he]
  simpa only [u, abs_mul, abs_of_pos (show 0 < 2*π by positivity)] using chord u

private theorem χ_mul_nat (t : ZMod p) (j : ℕ) : χ (t * (j : ZMod p)) = χ t ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.cast_succ, mul_add, mul_one, χ_add, ih, pow_succ]

/-- The progression version of the freezing estimate. -/
theorem freeze_progression (hA : ∀ x, ‖A x‖ ≤ 1) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hC : ∀ x, ‖C x‖ ≤ 1) (hγ : 0 ≤ γ) (hζ : 0 ≤ ζ) (x v : ZMod p) (w : ℕ)
    (hstep : ∀ r ∈ large C γ, ∃ a : ℤ, |((r*v).val : ℝ)/p - a| ≤ ζ/w)
    (t : ℕ) (ht : t < 2*w) :
    ‖mixed A B C (x + v*t) - mixed A B C x‖ ≤ 2*γ + 4*π*ζ := by
  have hw : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  apply freeze hA hB hC hγ (by positivity)
  intro r hr
  obtain ⟨a, ha⟩ := hstep r hr
  rw [mul_add, ← mul_assoc, χ_add, χ_mul_nat]
  calc
    _ ≤ (t : ℝ) * ‖χ (r*v) - 1‖ := Frozen.phase_steps (norm_χ _).le (norm_χ _).le t
    _ ≤ (2 * (w : ℝ)) * (2*π * (ζ/w)) := mul_le_mul (by exact_mod_cast ht.le)
      ((phase_bound _ a).trans (mul_le_mul_of_nonneg_left ha (by positivity)))
      (norm_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

#print axioms inversion
#print axioms parseval
#print axioms mass
#print axioms card_large
#print axioms disintegration
#print axioms coeff_mass
#print axioms freeze
#print axioms phase_bound
#print axioms freeze_progression

end Scales.Upper.Fourier
