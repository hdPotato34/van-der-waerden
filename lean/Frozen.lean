import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Freezing a cubic Fourier sum

The square mass controls the whole sum, so replacing all its phases with
their initial values costs at most the largest phase error. On a progression
the phase at slot j is the initial value times a j-th power.
-/

noncomputable section
namespace Scales.Upper.Frozen
open Finset

variable {ι : Type} {S : Finset ι} {a u v z : ι → ℂ} {η : ℝ}

def cubic (S : Finset ι) (a u : ι → ℂ) : ℂ :=
  ∑ r ∈ S, ((‖a r‖^2 : ℝ) : ℂ) * a r * u r

/-- An estimate in terms of the largest product of amplitude and phase. -/
theorem cubic_bound (ha : ∑ r ∈ S, ‖a r‖^2 ≤ 1) (hη : 0 ≤ η)
    (hu : ∀ r ∈ S, ‖a r‖ * ‖u r‖ ≤ η) : ‖cubic S a u‖ ≤ η := by
  unfold cubic
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ r ∈ S, ‖a r‖^2 * η := by
      apply sum_le_sum
      intro r hr
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (sq_nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hu r hr) (sq_nonneg _)
    _ ≤ η := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left hη ha

theorem amplitude_le (ha : ∑ r ∈ S, ‖a r‖^2 ≤ 1) (r : ι) (hr : r ∈ S) :
    ‖a r‖ ≤ 1 := by
  have hsq : ‖a r‖^2 ≤ 1 :=
    (single_le_sum (f := fun i => ‖a i‖^2) (fun _ _ => sq_nonneg _) hr).trans ha
  exact le_of_sq_le_sq (by simpa only [one_pow] using hsq : ‖a r‖^2 ≤ (1:ℝ)^2) zero_le_one

/-- Applied to the discarded small frequencies, this bounds the Fourier tail. -/
theorem tail (ha : ∑ r ∈ S, ‖a r‖^2 ≤ 1) (hη : 0 ≤ η)
    (hsmall : ∀ r ∈ S, ‖a r‖ ≤ η) (hu : ∀ r ∈ S, ‖u r‖ ≤ 1) :
    ‖cubic S a u‖ ≤ η :=
  cubic_bound ha hη fun r hr =>
    (mul_le_of_le_one_right (norm_nonneg _) (hu r hr)).trans (hsmall r hr)

theorem bounded (ha : ∑ r ∈ S, ‖a r‖^2 ≤ 1) (hu : ∀ r ∈ S, ‖u r‖ ≤ 1) :
    ‖cubic S a u‖ ≤ 1 :=
  tail ha zero_le_one (amplitude_le ha) hu

/-- Simultaneous perturbation with no dependence on the number of frequencies. -/
theorem freeze (ha : ∑ r ∈ S, ‖a r‖^2 ≤ 1) (hη : 0 ≤ η)
    (hu : ∀ r ∈ S, ‖u r‖ ≤ 1) (hv : ∀ r ∈ S, ‖v r‖ ≤ 1)
    (hd : ∀ r ∈ S, ‖u r - v r‖ ≤ η) :
    ‖cubic S a u‖ ≤ 1 ∧ ‖cubic S a v‖ ≤ 1 ∧ ‖cubic S a u - cubic S a v‖ ≤ η := by
  refine ⟨bounded ha hu, bounded ha hv, ?_⟩
  have he : cubic S a u - cubic S a v = cubic S a (fun r => u r - v r) := by
    simp only [cubic, ← sum_sub_distrib, mul_sub]
  rw [he]
  exact cubic_bound ha hη fun r hr =>
    (mul_le_of_le_one_left (norm_nonneg _) (amplitude_le ha r hr)).trans (hd r hr)

/-- A multiplier close to one moves a bounded phase by at most j times
its single-step change. -/
theorem phase_steps {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (j : ℕ) :
    ‖x * y^j - x‖ ≤ (j:ℝ) * ‖y - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ = ‖(x * y^j - x) * y + x * (y - 1)‖ := by rw [pow_succ]; congr 1; ring
      _ ≤ ‖x * y^j - x‖ + ‖y - 1‖ := by
        apply (norm_add_le _ _).trans
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hy)
          (mul_le_of_le_one_left (norm_nonneg _) hx)
      _ ≤ (j:ℝ) * ‖y - 1‖ + ‖y - 1‖ := add_le_add_left ih _
      _ = _ := by rw [Nat.cast_succ, add_mul, one_mul]

/-- A common length budget controls all slots of the progression at once. -/
theorem freeze_progression (ha : ∑ r ∈ S, ‖a r‖^2 ≤ 1)
    (hu : ∀ r ∈ S, ‖u r‖ ≤ 1) (hz : ∀ r ∈ S, ‖z r‖ ≤ 1)
    {l : ℕ} (hl : 0 < l) (hη : 0 ≤ η)
    (hstep : ∀ r ∈ S, ‖z r - 1‖ ≤ η / l) :
    ∀ j < l, ‖cubic S a (fun r => u r * z r ^ j)‖ ≤ 1 ∧
      ‖cubic S a (fun r => u r * z r ^ j) - cubic S a u‖ ≤ η := by
  intro j hj
  have hb (r : ι) (hr : r ∈ S) : ‖u r * z r ^ j‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hz r hr))).trans
      (hu r hr)
  have hd (r : ι) (hr : r ∈ S) : ‖u r * z r ^ j - u r‖ ≤ η := by
    calc
      _ ≤ (j:ℝ) * ‖z r - 1‖ := phase_steps (hu r hr) (hz r hr) j
      _ ≤ (l:ℝ) * (η / l) := mul_le_mul (by exact_mod_cast hj.le) (hstep r hr)
        (norm_nonneg _) (by positivity)
      _ = η := mul_div_cancel₀ _ (by positivity)
  exact ⟨bounded ha hb, (freeze ha hη hb hu hd).2.2⟩

#print axioms tail
#print axioms freeze
#print axioms phase_steps
#print axioms freeze_progression

end Scales.Upper.Frozen
