import DGuardPiece

/-! Projecting the retained points back to one prescribed graph. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper Admissible MaskRows LocalAffine BohrGeometry Finset Real
open scoped Classical BigOperators

variable {n p : ℕ} [Fact p.Prime] {U B : ℝ}
local notation "F" => ZMod p

def Controls (U : ℝ) (K E : Finset F) (g : F → ℂ) (f : F → F) : Prop :=
  (K.card : ℝ) ≤ 2^200 * (log U / log 2)^4 ∧
  (∀ ξ ∈ K, 1/U^A0 ≤ ‖g ξ‖) ∧
  (∃ φ : F → F, ∀ a a' : F, a ∈ E → a' ∈ E → Arc K (1/U^A0) (a-a') →
    f a - f a' = φ (a-a')) ∧
  ∀ u v : F, ∀ l : ℕ, 2 ≤ l → Arc K ((1/U^A0)/l) v →
    ∃ a d : F, ∀ j : ℕ, j < l → u+v*j ∈ E → f (u+v*j) = a+d*(u+v*j)

omit [Fact p.Prime] in
theorem empty_controls (U : ℝ) (g : F → ℂ) (f : F → F) :
    Controls U ∅ ∅ g f := by
  refine ⟨by rw [card_empty,Nat.cast_zero]; positivity,by simp,⟨0,by simp⟩,?_⟩
  exact fun _ _ _ _ _ => ⟨0,0,by simp⟩

theorem restrict_row (hu : 8 ≤ U) (hb : 0 < B) (hm : 1/B ≤ U^(3*15000))
    {c : (Fin (n+1) → F) → F → ℂ} (hc : IsAdmissible c)
    (D : Finset (Fin (n+1) → F)) (f : (Fin (n+1) → F) → F)
    {W : F → F → ℝ} (hW : ∀ x r, 0 ≤ W x r ∧ W x r ≤ 1)
    (h : Fin n → F) (hr : Mask.retained (X c h) (Mask.onGraph (ψ f h) (w c D f h)) W B) :
    ∃ E K : Finset F, B^16*p/8 ≤ E.card ∧ (∀ x ∈ E, Fin.cons x h ∈ D) ∧
      Controls U K E (masked c W h) (ψ f h) := by
  let V := Mask.applyMask (X c h) W
  let Y := Mask.applyMask (Mask.onGraph (ψ f h) (w c D f h)) W
  have hV : Mask.Row V := (MaskRows.row hc h).multiply hW
  have hy (x r : F) : 0 ≤ Y x r := by
    apply mul_nonneg _ (hW x r).1
    unfold Mask.onGraph
    split
    · exact (MaskRows.weight _ _ _ _ _).1
    · exact le_rfl
  have hle : Y ≤ V := by
    intro x r
    apply mul_le_mul_of_nonneg_right _ (hW x r).1
    unfold Mask.onGraph
    split
    · rename_i he
      rw [he]
      exact (MaskRows.weight _ _ _ _ _).2
    · exact sq_nonneg _
  have hY : Mask.Row Y := ⟨hy,fun x => (sum_le_sum fun r _ => hle x r).trans (hV.2 _)⟩
  have hmass : B ≤ mass Y := by rw [mass_eq]; exact hr.1
  obtain ⟨_,H,hh,hh',hz,hl,hd⟩ := parameters hu hb hm
  obtain ⟨K,S,φ,hK,hf,hS,hs,_,hg,ha⟩ := short_row hV hY hle hb hmass hr.2 hh hh'
  have hpoint (y : Pt p) (hmem : y ∈ S) :
      Fin.cons y.1 h ∈ D ∧ y.2 = ψ f h y.1 := by
    have hp := hs y hmem
    simp only [Y,Mask.applyMask,Mask.onGraph,w] at hp
    by_cases he : y.2 = ψ f h y.1
    · by_cases hm : Fin.cons y.1 h ∈ D
      · exact ⟨hm,he⟩
      · simp [hm,he] at hp
    · simp [he] at hp
  have hgraph (x) (hx : x ∈ S.image Prod.fst) : (x,ψ f h x) ∈ S := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rwa [← (hpoint y hy).2,Prod.mk.eta]
  have he : masked c W h = spec (col V) := by
    simp only [masked,spec,col,V,Mask.applyMask,X,Complex.ofReal_sum]
  refine ⟨S.image Prod.fst,K,?_,?_,(Nat.cast_le.mpr hK).trans hd,
    fun ξ hξ => hl.trans (by rw [he]; exact hf _ hξ),⟨φ,?_⟩,?_⟩
  · have hc' : (S.image Prod.fst).card = S.card := by
      apply card_image_iff.mpr
      intro a ha b hb hab
      exact Prod.ext hab ((hpoint a ha).2.trans (by rw [hab]; exact (hpoint b hb).2.symm))
    rw [hc']
    apply hS.trans
    calc
      _ ≤ ∑ _y ∈ S, (1:ℝ) := sum_le_sum fun y _ =>
        (hle y.1 y.2).trans ((single_le_sum (fun r _ => hV.1 y.1 r)
          (mem_univ y.2)).trans (hV.2 _))
      _ = _ := by simp
  · exact fun x hx => (hpoint _ (hgraph x hx)).1
  · exact fun x y hx hy ha => hg _ (hgraph x hx) _ (hgraph y hy)
      (ball_mono hz (arc_iff.mpr ha))
  · intro u v l hll hav
    have hv := arc_iff.mp (ball_mono (div_le_div_of_nonneg_right hz (Nat.cast_nonneg l))
      (arc_iff.mpr hav))
    obtain ⟨a,d,had⟩ := ha u v l hll hv
    exact ⟨a,d,fun j hj hmem => had _ (hgraph _ hmem) j hj rfl⟩

end Scales.Double.Guard
