import DEntApprox
import DEntChang

/-!
# Simultaneous smoothing with explicit parameters

Every nonzero Fourier coefficient of the real approximants lies in
the same canonical half-spectrum and has a witness on the left.
-/

noncomputable section
namespace Scales.Double.Entropy
open Scales.Double.Delete Finset Scales.Upper.Fourier
open scoped ComplexConjugate

variable {p : ℕ} [NeZero p] {A B : Type} [Fintype A] [Fintype B]
local notation "F" => ZMod p
variable {μ : ZMod p × A → ℝ} {j : ℕ}

open scoped BigOperators
open Real

def level (M α : ℝ) := M + log (100 / α)

def depth (M α : ℝ) : ℕ := ⌈4 * level M α⌉₊

def probes (M α : ℝ) : ℕ := ⌈10000 * M * (depth M α : ℝ)^2 / α^2⌉₊

def threshold (M α : ℝ) := exp (-4 * level M α)

variable {M α : ℝ}

theorem level_pos (hM : 1 ≤ M) (hα : 0 < α) (hα' : α ≤ 1/4) : 0 < level M α := by
  have h := Real.log_nonneg (show 1 ≤ 100 / α by rw [le_div_iff₀ hα]; linarith)
  unfold level
  linarith

theorem probes_pos (hM : 1 ≤ M) (hα : 0 < α) (hα' : α ≤ 1/4) : 0 < probes M α := by
  have hd : 0 < depth M α := Nat.ceil_pos.mpr (mul_pos (by norm_num) (level_pos hM hα hα'))
  have h := one_pos.trans_le hM
  exact Nat.ceil_pos.mpr (by positivity)

theorem calibration (hM : 1 ≤ M) (hα : 0 < α) (hα' : α ≤ 1/4) :
    (depth M α:ℝ) * (2 * √(M / (2*probes M α))) +
    ((1/2:ℝ)^depth M α * exp M + exp M^2 * threshold M α) ≤ α := by
  have hp : (0:ℝ) < probes M α := Nat.cast_pos.mpr (probes_pos hM hα hα')
  have h₀ := one_pos.trans_le hM
  have hl := log_nonneg (show 1 ≤ 100 / α by rw [le_div_iff₀ hα]; linarith)
  have hd : 4 * (M + log (100/α)) ≤ (depth M α:ℝ) := Nat.le_ceil _
  have hn : 10000 * M * (depth M α : ℝ)^2 ≤ probes M α * α^2 :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have h₁ : (depth M α:ℝ) * (2 * √(M / (2*probes M α))) ≤ α / 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc,
      ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [mul_nonneg h₀.le (sq_nonneg (depth M α:ℝ))]
  have h₂ : (1/2:ℝ)^depth M α * exp M ≤ α/100 := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity)
      (by positivity), log_pow, one_div, log_inv, log_exp, show α / 100 = (100/α)⁻¹ by rw [inv_div], log_inv]
    have hhalf : (1:ℝ)/2 ≤ log 2 := by
      convert one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num) using 1
      norm_num
    linarith [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (depth M α) : (0:ℝ) ≤ _)]
  have h₃ : exp M^2 * threshold M α ≤ α/100 := by
    rw [threshold, ← exp_nat_mul, ← exp_add, ← log_le_log_iff (by positivity)
      (by positivity), log_exp, show α / 100 = (100/α)⁻¹ by rw [inv_div], log_inv, level]
    norm_num
    linarith
  linarith

def polynomial (a : F → A) (b : F → B) (M α : ℝ) :=
  approx a b (probes M α) (depth M α) (threshold M α)

theorem smooth_error (a : F → A) (b : F → B) (hM : 1 ≤ M) (hα : 0 < α)
    (hα' : α ≤ 1/4) (ha : log (Fintype.card A) ≤ M) (hb : log (Fintype.card B) ≤ M) :
    (𝔼 x, ∑ i, ∑ k, |conditional a b i k x - polynomial a b M α i k x|) ≤ α := by
  exact (approx_error a b (probes_pos hM hα hα') _ (exp_pos _).le
    (le_exp_of_log_le ha) (le_exp_of_log_le hb) hb).trans (calibration hM hα hα')

theorem smooth_mass (a : F → A) (b : F → B) (hM : 1 ≤ M) (hα : 0 < α)
    (hα' : α ≤ 1/4) (ha : log (Fintype.card A) ≤ M) (hb : log (Fintype.card B) ≤ M) :
    ∑ i, ∑ k, ∑ r, ‖fourier (polynomial a b M α i k) r‖ ≤ exp M :=
  approx_mass a b (probes_pos hM hα hα') _ _ (le_exp_of_log_le ha) (le_exp_of_log_le hb)

end Scales.Double.Entropy
