import DGeneralProduct
import DGeneralScale

/-! Passing the common approximation error back through the rounded
products and the variational multiplier. -/

noncomputable section
namespace Scales.Double.General
open Scales.Upper Scales.Upper.CubeDefs Finset Real
open scoped BigOperators Classical

variable {p s a R C : ℕ} {δ K ε X : ℝ}
local notation "F" => ZMod p

open Joint

def recover (s : ℕ) (K ε : ℝ) (x : ℝ) := mult s K ε * (2*x-1)

theorem ordinary_map {Z Y : Type} {f : Fin p → Y} {L L' : ℝ}
    (h : Approx.Ordinary p L f) (hl : L' ≤ L) (g : Y → Z) :
    Approx.Ordinary p L' (fun x => g (f x)) := by
  obtain ⟨I,fin,r,d,m,hd,hm,e,he,hc⟩ := h
  exact ⟨I,fin,r,d,m,hd,fun i => hl.trans (hm i),e,he,fun i j k => congrArg g (hc i j k)⟩

variable [Fact p.Prime]

theorem error (h : Setting s R K ε) [Nonempty (Fin a)]
    {D : F → ℂ} {b : Bool} {g : Fin a → F → ℝ}
    (hg : ∀ j x, |g j x| ≤ 1) (j : Fin a)
    (hv : (𝔼 x, |part b (D x)/K - mult s K ε * Dualize.dual s (g j) x|) ≤ eta K ε)
    {f : Fin p → Fin a → ℝ}
    (hf : (𝔼 x : Fin p, ‖rounded s g (precision s K ε) (x.val:F) - f x‖) ≤ precision s K ε) :
    (𝔼 x : Fin p, |part b (D (x.val:F))/K - recover s K ε (f x j)|) ≤ 2*eta K ε := by
  let M := mult s K ε
  let δ := precision s K ε
  let a₀ (x : Fin p) := |part b (D (x.val:F))/K - M*Dualize.dual s (g j) (x.val:F)|
  let e (x : Fin p) := ‖rounded s g δ (x.val:F) - f x‖
  have hpt (x : Fin p) :
      |part b (D (x.val:F))/K - recover s K ε (f x j)| ≤
        a₀ x + M * (2^s * δ + 2*e x) := by
    let y := rounded s g δ (x.val:F) j
    have he : |y-f x j| ≤ e x := by
      have h' : ‖rounded s g δ (x.val:F) - f x‖ ≤ e x := le_rfl
      rw [pi_norm_le_iff_of_nonempty] at h'
      specialize h' j
      rwa [Pi.sub_apply,Real.norm_eq_abs] at h'
    apply (abs_sub_le _ (M * Dualize.dual s (g j) (x.val:F)) _).trans
    apply add_le_add le_rfl
    change |M*_ - M*(2*f x j-1)| ≤ _
    rw [← mul_sub,abs_mul,abs_of_pos h.mult_pos]
    apply mul_le_mul_of_nonneg_left _ h.mult_pos.le
    apply (abs_sub_le _ (2*y-1) _).trans
    apply add_le_add (dual_close g hg h.prec_pos s _ j)
    rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  apply (expect_le_expect (s:=univ) (fun x _ => hpt x)).trans
  rw [expect_add_distrib,← mul_expect,expect_add_distrib,Fintype.expect_const,← mul_expect]
  rw [Approx.field_mean] at hv
  rw [two_mul (eta K ε)]
  exact add_le_add hv ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 2))) h.mult_pos.le).trans h.prec_error)

end Scales.Double.General
