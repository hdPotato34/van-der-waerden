import DEntMark
import DEntRiesz

/-!
# Chang's bound for the relative half-spectrum
-/

noncomputable section
namespace Scales.Double.Entropy
open Scales.Double.Delete Finset Scales.Upper.Fourier
open scoped ComplexConjugate

variable {p : ℕ} [NeZero p] {A B : Type} [Fintype A] [Fintype B]
local notation "F" => ZMod p
variable {μ : ZMod p × A → ℝ} {j : ℕ}

theorem log_small {t : ℝ} (ht : |t| ≤ 1/4) :
    t - 1/16 ≤ Real.log (1+t) := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have hp : 0 < 1+t := by linarith
  have hs := scalar_bound hp.le one_pos.le (fun _ => one_pos)
  rw [atom, Real.log_one, sub_zero] at hs
  have h₂ : 0 ≤ 3+6*t+2*t^2 := by nlinarith [sq_nonneg t]
  have he : t-t^2 ≤ Real.log (1+t) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(1+t+2*1)*(1+t) by positivity)
    linarith [mul_nonneg (sq_nonneg t) h₂]
  exact le_trans (by nlinarith) he

omit [NeZero p] in
theorem wave_le {c : F → ℂ} (hc : ∀ r, ‖c r‖ ≤ 1) (r x : F) : |wave c r x / 4| ≤ 1/4 := by
  rw [wave, abs_div, abs_of_pos (show (0:ℝ) < 4 by norm_num)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (Complex.abs_re_le_norm _).trans
  simpa [norm_mul] using hc r

omit [NeZero p] in
theorem factor_pos {c : F → ℂ} (hc : ∀ r, ‖c r‖ ≤ 1) (r x : F) :
    0 < 1 + wave c r x / 4 := by
  linarith [(abs_le.mp (wave_le hc r x)).1]

def align (K : F → ℝ) (r : F) := mult K r / (‖mult K r‖ : ℂ)

theorem align_norm (K : F → ℝ) (r : F) : ‖align K r‖ ≤ 1 := by
  by_cases h : mult K r = 0
  · simp [align, h]
  · simp [align, div_self (norm_ne_zero_iff.mpr h)]

theorem align_avg (K : F → ℝ) (r : F) :
    ∑ x, K x * wave (align K) r x = ‖mult K r‖ := by
  have he : (∑ x, (K x : ℂ) * (align K r * χ (r*x))) = (‖mult K r‖ : ℂ) := by
    have h₁ : align K r * conj (mult K r) = (‖mult K r‖ : ℂ) := by
      by_cases h : mult K r = 0
      · simp [h]
      rw [align, div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr h)]
    rw [← h₁]
    simp only [mult, map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hre (x : ℝ) (z : ℂ) : ((x:ℂ)*z).re = x*z.re := by simp
  simpa only [Complex.re_sum, hre, Complex.ofReal_re, wave] using congrArg Complex.re he

theorem riesz_log_lower {K : F → ℝ} (h : Law K) {s : Finset F}
    (hs : ∀ r ∈ s, 1/2 ≤ ‖mult K r‖) :
    (s.card:ℝ)/16 ≤ ∑ x, K x * Real.log (riesz (align K) s x) := by
  have hr (r : F) (hr : r ∈ s) :
      (1:ℝ)/16 ≤ ∑ x, K x * Real.log (1 + wave (align K) r x / 4) := by
    apply le_trans _ (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
      (log_small (wave_le (align_norm K) r x)) (h.nn x)))
    simp only [mul_sub, ← mul_div_assoc, sum_sub_distrib, ← sum_over, ← sum_mul, h.total,
      align_avg]
    linarith [hs r hr]
  have hl (x : F) : Real.log (riesz (align K) s x) =
      ∑ r ∈ s, Real.log (1 + wave (align K) r x / 4) :=
    Real.log_prod fun _ _ => (factor_pos (align_norm K) _ _).ne'
  simp_rw [hl, mul_sum]
  rw [sum_comm]
  simpa only [sum_const, nsmul_eq_mul, mul_one_div] using sum_le_sum hr

theorem riesz_log_upper {K : F → ℝ} (h : Law K) {s : Finset F} (hd : Dissociated s) :
    ∑ x, K x * Real.log (riesz (align K) s x) ≤ kl K (uniform F) := by
  let q := riesz (align K) s
  have hq (x : F) : 0 < q x := prod_pos fun _ _ => factor_pos (align_norm K) _ _
  have hh : Law (fun x => q x / p) := by
    constructor
    · intro x; exact div_nonneg (hq x).le (by positivity)
    · rw [← sum_over, riesz_sum _ s hd, div_self (NeZero.ne (p : ℝ))]
  have hk := kl_nonneg h hh (fun x _ => div_pos (hq x) (Nat.cast_pos.mpr (NeZero.pos p)))
  have he (x : F) : atom (K x) (q x / p) =
      atom (K x) (uniform F x) - K x * Real.log (q x) := by
    rw [atom, atom, Real.log_div (hq x).ne' (NeZero.ne (p : ℝ)), uniform, ZMod.card,
      Real.log_inv]
    ring
  simp only [kl, he, sum_sub_distrib] at hk
  exact sub_nonneg.mp hk

theorem chang {K : F → ℝ} (h : Law K) {s : Finset F}
    (hd : Dissociated s) (hs : ∀ r ∈ s, 1/2 ≤ ‖mult K r‖) :
    (s.card : ℝ) ≤ 16 * kl K (uniform F) := by
  linarith [(riesz_log_lower h hs).trans (riesz_log_upper h hd)]

theorem mark_rank (a : F → A) (m : ℕ) {s : Finset F}
    (hs : ∀ r ∈ s, 1/2 ≤ ‖mult (kernel (mark a) m) r‖) :
    (rank s : ℝ) ≤ 16 * m * Real.log (Fintype.card A) := by
  have hd := chang (kernel_law (mark_law a) m) (basis_spec s).2.1
    (fun r hr => hs r ((basis_spec s).1 hr))
  rw [rank, mul_assoc]
  exact hd.trans (mul_le_mul_of_nonneg_left ((kernel_kl (mark_law a) m).trans
    (mul_le_mul_of_nonneg_left (mark_cost a) (Nat.cast_nonneg _))) (by norm_num))

#print axioms chang
#print axioms mark_rank

end Scales.Double.Entropy
