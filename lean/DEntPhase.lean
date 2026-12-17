import DEntKernel
import Fourier

/-!
# Fourier multipliers of the shift kernel

The posterior mean of the hidden phase is the optimal predictor in
squared error. Its second moment equals the multiplier. Working with
the hidden shift also handles the empty history and randomized labels.
-/

noncomputable section
namespace Scales.Double.Entropy
open Finset Scales.Upper.Fourier
open scoped ComplexConjugate

variable {p : ℕ} [NeZero p] {A B : Type} [Fintype A] [Fintype B]
local notation "F" => ZMod p
variable {μ : ZMod p × A → ℝ} {j : ℕ}

def mult (K : F → ℝ) (r : F) : ℂ := ∑ d, (K d : ℂ) * conj (χ (r*d))

def phase (μ : F × A → ℝ) (r : F) (w : Word F A j) : ℂ :=
  ∑ v, (posterior μ w v : ℂ) * χ (r*v)

theorem norm_mult {K : F → ℝ} (h : Law K) (r : F) : ‖mult K r‖ ≤ 1 := by
  unfold mult
  apply (norm_sum_le _ _).trans
  simp [abs_of_nonneg (h.nn _), h.total]

theorem phase_mul (h : Law μ) (r : F) (w : Word F A j) :
    (evidence μ w : ℂ) * phase μ r w = ∑ v, (likelihood μ w v : ℂ) * χ (r*v) := by
  rw [phase, mul_sum]
  apply sum_congr rfl
  intro v _
  rw [← mul_assoc, ← Complex.ofReal_mul]
  rcases (evidence_nn h w).eq_or_lt with he | he
  · have hz := le_antisymm ((le_evidence h w v).trans_eq he.symm) (likelihood_nn h w v)
    rw [← he, zero_mul, hz]
  rw [posterior, mul_div_cancel₀ _ he.ne']

theorem phase_cross (μ : F × A → ℝ) (r v : F) (j : ℕ) :
    ∑ w : Word F A j, (likelihood μ w v : ℂ) * χ (r*v) * conj (phase μ r w) =
      mult (kernel μ j) r := by
  simp only [phase, map_sum, map_mul, Complex.conj_ofReal, mul_sum]
  rw [sum_comm]
  apply Fintype.sum_equiv (Equiv.subRight v)
  intro t
  change _ = (kernel μ j (t-v) : ℂ) * conj (χ (r*(t-v)))
  rw [← posterior_avg, Complex.ofReal_sum, sum_mul]
  apply sum_congr rfl
  intro w _
  rw [Complex.ofReal_mul, conj_χ, conj_χ, show -(r*(t-v)) = r*v + -(r*t) by ring, χ_add]
  ring

def energy (μ : F × A → ℝ) (j : ℕ) (r : F) :=
  ∑ w : Word F A j, evidence μ w * ‖phase μ r w‖^2

theorem energy_eq (h : Law μ) (j : ℕ) (r : F) :
    (energy μ j r : ℂ) = p * mult (kernel μ j) r := by
  have he (w : Word F A j) : (evidence μ w : ℂ) * (‖phase μ r w‖ : ℂ)^2 =
      ∑ v, (likelihood μ w v : ℂ) * χ (r*v) * conj (phase μ r w) := by
    rw [← sum_mul, ← phase_mul h, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  simp only [energy, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, he]
  rw [sum_comm]
  simp [phase_cross, ZMod.card]

theorem mult_eq (h : Law μ) (j : ℕ) (r : F) :
    mult (kernel μ j) r = ((energy μ j r / p : ℝ) : ℂ) := by
  rw [Complex.ofReal_div, energy_eq h, Complex.ofReal_natCast, mul_div_cancel_left₀ _
    (NeZero.ne (p : ℂ))]

theorem mult_nn (h : Law μ) (j : ℕ) (r : F) : 0 ≤ (mult (kernel μ j) r).re := by
  rw [mult_eq h, Complex.ofReal_re]
  exact div_nonneg (sum_nonneg fun _ _ => mul_nonneg (evidence_nn h _) (sq_nonneg _))
    (Nat.cast_nonneg _)

def payoff (r v : F) (z : ℂ) : ℝ :=
  2 * (χ (r*v) * conj z).re - ‖z‖^2

def gain (μ : F × A → ℝ) (r : F) (f : Word F A j → ℂ) :=
  ∑ v, ∑ w, likelihood μ w v * payoff r v (f w)

theorem gain_eq (h : Law μ) (r : F) (f : Word F A j → ℂ) :
    gain μ r f =
      energy μ j r - ∑ w, evidence μ w * ‖phase μ r w - f w‖^2 := by
  rw [gain, sum_comm, energy, ← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  have he := congrArg Complex.re (congrArg (fun z : ℂ => z * conj (f w)) (phase_mul h r w))
  have hre (x : ℝ) (z : ℂ) : ((x:ℂ)*z).re = x * z.re := by simp
  simp only [sum_mul, Complex.re_sum, mul_assoc, hre] at he
  simp only [payoff, mul_sub, sum_sub_distrib, ← sum_mul,
    mul_left_comm (likelihood μ w _) (2:ℝ), ← mul_sum, ← he]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  unfold evidence
  ring

theorem gain_le (h : Law μ) (r : F) (f : Word F A j → ℂ) :
    gain μ r f ≤ energy μ j r := by
  rw [gain_eq h]
  exact sub_le_self _ (sum_nonneg fun _ _ => mul_nonneg (evidence_nn h _) (sq_nonneg _))

theorem gain_phase (h : Law μ) (j : ℕ) (r : F) :
    gain μ r (fun w : Word F A j => phase μ r w) = energy μ j r := by
  simp [gain_eq h]

theorem energy_step (h : Law μ) (j : ℕ) (r : F) :
    energy μ j r ≤ energy μ (j+1) r := by
  let f (w : Word F A (j+1)) := phase μ r (Fin.tail w)
  apply le_trans _ (gain_le h r f)
  rw [← gain_phase h j, gain, gain]
  apply le_of_eq
  apply sum_congr rfl
  intro v _
  conv_rhs => rw [sum_cons]
  simp only [f, Fin.tail_cons, likelihood_cons, ← sum_mul, ← mul_sum, (draw_law h v).total,
    mul_one]

theorem mult_norm (h : Law μ) (j : ℕ) (r : F) :
    ‖mult (kernel μ j) r‖ = energy μ j r / p := by
  have ht := mult_nn h j r
  rw [mult_eq h, Complex.ofReal_re] at ht
  rw [mult_eq h, Complex.norm_of_nonneg ht]

theorem mult_mono (h : Law μ) (r : F) :
    Monotone (fun j => ‖mult (kernel μ j) r‖) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [mult_norm h, mult_norm h]
  exact div_le_div_of_nonneg_right (energy_step h j r) (Nat.cast_nonneg _)

lemma complex_sum_over {I : Type} (s : Finset I) (f : I → ℂ) (z : ℂ) :
    (∑ i ∈ s, f i) / z = ∑ i ∈ s, f i / z := by
  simp only [div_eq_mul_inv, sum_mul]

theorem smooth_mult (h : Law μ) {m : ℕ} (hm : 0 < m) (r : F) :
    ‖mult (smooth μ m) r‖ ≤ ‖mult (kernel μ m) r‖ := by
  have he : mult (smooth μ m) r = (∑ j ∈ range m, mult (kernel μ j) r) / m := by
    simp only [mult, smooth, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum,
      div_mul_eq_mul_div, sum_mul, ← complex_sum_over]
    rw [sum_comm]
  rw [he, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : (0:ℝ) < m)]
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_sum (fun j hj => mult_mono h r (mem_range.mp hj).le))
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

#print axioms mult_eq
#print axioms mult_mono
#print axioms smooth_mult

end Scales.Double.Entropy
