import DGeneralParts

/-! Uniformity norm tests. All real and imaginary coordinates use the
same partition, with radial clipping for the final complex values. -/
noncomputable section
namespace Scales.Double.General
open Scales.Upper Scales.Upper.CubeDefs Finset Real
open scoped BigOperators Classical

variable {p s a R C : ℕ} {δ K ε X : ℝ}
local notation "F" => ZMod p

open Joint
variable [Fact p.Prime]

theorem dual (hbox : Order.Spectral C) (hs : 2 ≤ s) (hr : 1 ≤ R)
    (hk : 1 ≤ K) (he : 0 < ε) (he' : ε ≤ 1/2)
    (D : Fin R → F → ℂ) (ht : ∀ j, Test s K (D j))
    (hp : height C s R K ε ≤ log p) :
    ∃ f : Fin p → Fin R → ℂ, (∀ x j, ‖f x j‖ ≤ 1) ∧
      Approx.Ordinary p ((p:ℝ)^(1/height C s R K ε)) f ∧
      ∀ j, (𝔼 x : Fin p, ‖D j (x.val:F) - f x j‖) ≤ ε := by
  have h : Setting s R K ε := ⟨hs,hr,hk,he,he'⟩
  let a := Fintype.card (Fin R × Bool)
  let e : (Fin R × Bool) ≃ Fin a := Fintype.equivFin _
  have ha : (a:ℝ) = 2*R := by simp [a,mul_comm]
  obtain ⟨g,hg,hg'⟩ := parts hbox h ha (fun j => D (e.symm j).1)
    (fun j => (e.symm j).2) (fun _ => ht _) hp
  let restore (z : Fin a → ℝ) (j : Fin R) := combine K (z (e (j,false))) (z (e (j,true)))
  refine ⟨fun x => restore (g x),fun _ _ => clip_le _,ordinary_map hg le_rfl restore,fun j => ?_⟩
  have hpart (b : Bool) :
      (𝔼 x : Fin p, |part b (D j (x.val:F))/K - g x (e (j,b))|) ≤ 2*eta K ε := by
    simpa only [e.symm_apply_apply] using hg' (e (j,b))
  apply (expect_le_expect (s:=univ) (fun x : Fin p => fun _ =>
    combine_error h.scale_pos ((ht j).1 (x.val:F))
      (g x (e (j,false))) (g x (e (j,true))))).trans
  rw [← mul_expect,expect_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add (hpart false) (hpart true))
    (by linarith : 0 ≤ 2*K)).trans
  unfold eta
  have hk' := h.scale_pos
  field_simp
  linarith

#print axioms dual

end Scales.Double.General
