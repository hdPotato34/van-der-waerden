import DEntKL
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Total variation consequence

A scalar logarithmic inequality with a cubic derivative gives the sharp
Pinsker constant by completing a square and summing over the atoms.
-/

noncomputable section
namespace Scales.Double.Entropy
open Finset Real

private def gap (x : ℝ) :=
  log x - (x-1)/x - 3*(x-1)^2 / (2*x*(x+2))

private theorem gap_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt gap ((x-1)^3 / (x^2*(x+2)^2)) x := by
  have h := hasDerivAt_id' x
  have h₁ := (h.sub_const 1).div h hx.ne'
  have h₂ := (((h.sub_const 1).pow 2).const_mul 3).div
    ((h.const_mul 2).mul (h.add_const 2)) (show 2*x*(x+2) ≠ 0 by positivity)
  convert ((hasDerivAt_log hx.ne').sub h₁).sub h₂ using 1
  · rfl
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

private theorem gap_nn {x : ℝ} (hx : 0 < x) : 0 ≤ gap x := by
  have hd {S : Set ℝ} (hS : ∀ y ∈ S, 0 < y) : DifferentiableOn ℝ gap S :=
    fun y hy => (gap_deriv (hS y hy)).differentiableAt.differentiableWithinAt
  have he : gap 1 = 0 := by simp [gap]
  rw [← he]
  rcases le_total 1 x with h | h
  · have hf := hd (S := Set.Ici 1) (fun _ hy => one_pos.trans_le hy)
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1) hf.continuousOn
      (hf.mono interior_subset) _ (show 1 ≤ (1:ℝ) from le_rfl) h h
    intro y hy
    have hy' : 1 ≤ y := interior_subset hy
    rw [(gap_deriv (one_pos.trans_le hy')).deriv]
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr hy') _) (by positivity)
  · have hf := hd (S := Set.Icc x 1) (fun _ hy => hx.trans_le hy.1)
    apply antitoneOn_of_deriv_nonpos (convex_Icc x 1) hf.continuousOn
      (hf.mono interior_subset) _ ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    intro y hy
    have hy' := Set.mem_Icc.mp (interior_subset hy)
    rw [(gap_deriv (hx.trans_le hy'.1)).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    rw [pow_succ]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hy'.2)

theorem scalar_bound {p q : ℝ} (hp : 0 ≤ p) (_hq : 0 ≤ q) (hac : 0 < p → 0 < q) :
    3*(p-q)^2 ≤ 2*(p+2*q)*(atom p q - p + q) := by
  rcases hp.eq_or_lt with hz | h
  · rw [← hz, atom_zero]
    nlinarith [sq_nonneg q]
  have hq' := hac h
  have hg := gap_nn (div_pos h hq')
  rw [gap, log_div h.ne' hq'.ne'] at hg
  field_simp at hg
  unfold atom
  linarith

private theorem dual_scalar {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hac : 0 < p → 0 < q) (t : ℝ) :
    6*t*|p-q| - t^2*(p+2*q) ≤ 6*(atom p q - p + q) := by
  rcases (show 0 ≤ p + 2*q by positivity).eq_or_lt with he | he
  · have hp' : p = 0 := by linarith
    have hq' : q = 0 := by linarith
    simp [hp', hq']
  have hs := sq_nonneg (3*|p-q| - t*(p+2*q))
  rw [sub_sq, mul_pow, sq_abs] at hs
  apply le_of_mul_le_mul_left _ he
  linarith [scalar_bound hp hq hac]

variable {I : Type} [Fintype I]

def tv (p q : I → ℝ) := (∑ i, |p i - q i|) / 2

theorem pinsker {p q : I → ℝ} (hp : Law p) (hq : Law q)
    (hac : ∀ i, 0 < p i → 0 < q i) : 2 * tv p q ^ 2 ≤ kl p q := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    dual_scalar (hp.nn i) (hq.nn i) (hac i) (∑ a, |p a - q a|))
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hp.total, hq.total] at h
  unfold tv kl
  linarith



variable {G A B : Type} [Fintype G] [AddCommGroup G] [Fintype A] [Fintype B]
variable {μ : G × A → ℝ} {ν : G × B → ℝ} {j : ℕ}

theorem canonical_tv (hμ : Law μ) (hν : Law ν) {m : ℕ} (hm : 0 < m) :
    tv (joint μ ν) (conv (smooth μ m) (joint μ ν)) ≤
      √((log (Fintype.card G) - condEntropy ν) / (2*m)) := by
  have h := (pinsker (joint_law hμ hν) (conv_law (smooth_law hμ hm) (joint_law hμ hν))
    (smooth_ac hμ hν hm)).trans (canonical_kl hμ hν hm)
  apply Real.le_sqrt_of_sq_le
  rw [mul_comm (2:ℝ), ← div_div]
  linarith

#print axioms canonical_tv

end Scales.Double.Entropy
