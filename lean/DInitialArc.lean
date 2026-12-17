import DInitialPending
import DOrderBox

/-! From a phase bound on root packet entries to the arc needed for cutting. -/
noncomputable section
namespace Scales.Double.Initial
open Scales.Upper Transfer Transport Delete Finset Real
open scoped Classical BigOperators

variable {n p k H W v r : ℕ} {R : Type}
local notation "F" => ZMod p
local notation "Pt" => Fin n → F

theorem root_subset (d : Base n p k H R) (y : Pt) :
    d.D y ⊆ values d.D d.A (root n p) y := by
  intro x hx
  refine mem_biUnion.mpr ⟨fun _ => none,mem_choices.mpr (fun _ _ => rfl),?_⟩
  rwa [show shifted d.A (fun _ => none) (loc (root n p) y) = y by
    funext i; simp [shifted,loc,root,entry]]

theorem arc_span [NeZero p] {A B : Finset F} {δ ζ : ℝ}
    (h : ∀ x ∈ A, SignedSpan B x) (hδ : 0 ≤ δ)
    (hc : B.card*δ ≤ ζ) (hs : ∀ x ∈ B, Small (v:F) x δ) :
    LocalAffine.Arc A ζ (v:F) := by
  intro x hx
  obtain ⟨M,hM,he⟩ := rows_of_budget (u := fun _ : Unit => x) (v := fun y : B => y.val)
    (fun _ => ⟨B,(h _ hx).budget,fun z hz => ⟨⟨z,hz⟩,rfl⟩⟩)
  have hq := hM.small (fun j => hs _ j.property) hδ ()
  rw [← he] at hq
  rw [mul_comm]
  exact (Quiet.mono hq hc).near_val

theorem tol_le {L D : ℝ} (hw : 0 < W) (hlog : D ≤ log W)
    (he : (r:ℝ)*(1+exp L)^(n+1) ≤ exp D) :
    r * tol L (n+1) W ≤ 1/(W:ℝ)^2 := by
  have hw' : 1 ≤ (W:ℝ) := by exact_mod_cast hw
  have he' := he.trans ((exp_le_exp.mpr hlog).trans_eq (exp_log (by positivity)))
  unfold tol
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (W:ℝ)*(W:ℝ)^2 := mul_le_mul_of_nonneg_right he' (by positivity)
    _ = (W:ℝ)^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ hw' (by decide)

theorem arc_root [NeZero p] (d : Base n p k H R) {L D : ℝ} (A : Finset F) (y : Pt)
    (hc : (d.D y).card ≤ r) (h : ∀ x ∈ A, SignedSpan (d.D y) x)
    (hw : 0 < W) (hlog : D ≤ log W)
    (he : (r:ℝ)*(1+exp L)^(n+1) ≤ exp D)
    (hs : ∀ i, Small (v:F) (d.V (root n p) y i) (tol L (n+1) W)) :
    LocalAffine.Arc A (1/(W:ℝ)^2) (v:F) := by
  have ht : 0 ≤ tol L (n+1) W := by unfold tol; positivity
  apply arc_span h ht ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) ht).trans
    (tol_le hw hlog he))
  intro x hx
  obtain ⟨i,rfl⟩ := (d.lists _ _).covers x (root_subset d y hx)
  exact hs i

#print axioms arc_root
end Scales.Double.Initial
