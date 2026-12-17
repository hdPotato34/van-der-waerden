import DInitialBounds

/-! The permanent exceptional set is the union of the record exception
and the stable-deletion exception, in that order. -/
noncomputable section
namespace Scales.Double.Initial
open Transfer Transport Delete Finset Real
open scoped Classical BigOperators

variable {n p k H r G : ℕ} {B α L Ltop D γ η X : ℝ}
local notation "F" => ZMod p
local notation "Pt" => Fin n → F

theorem exists_lists {s : Finset F} (hc : s.card ≤ r) :
    ∃ Y : Fin r → F, Lists s Y := by
  let e := Fintype.equivFin ↥s
  let Y := fun i : Fin r => if h : i.val < Fintype.card ↥s then
    (e.symm ⟨i.val,h⟩).val else 0
  refine ⟨Y,?_,?_⟩
  · intro x hx
    let i := e ⟨x,hx⟩
    have hi := i.isLt
    refine ⟨⟨i.val,hi.trans_le (by simpa using hc)⟩,?_⟩
    unfold Y
    rw [dite_eq_left hi]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)
  · intro i
    unfold Y
    split
    · exact Or.inr (Subtype.property _)
    · exact Or.inl rfl

theorem drop_sub (Λ : (Pt) → Finset F) (E : Finset (Pt)) (x : Pt) :
    Delete.drop Λ E x ⊆ Λ x := by
  unfold Delete.drop
  split
  · exact empty_subset _
  · exact Subset.rfl

variable [NeZero p]

def Almost (Λ : (Pt) → Finset F) (B α : ℝ) : Prop :=
  ∃ E : Finset (Pt), (E.card:ℝ) ≤ α/8 * Fintype.card (Pt) ∧ Covers (Delete.drop Λ E) B

theorem thin {Λ : (Pt) → Finset F} (hc : Almost Λ B α)
    (hg : GridBound Λ r k) (hs : ∀ x, DimLE (Λ x) r)
    (hd : (2 * n * r : ℝ) / ((k:ℝ) + 1) ≤ α/8) :
    ∃ (A : (Pt) → Finset F) (E : Finset (Pt)),
      Covers A B ∧ Stable A k ∧ (∀ x, (A x).card ≤ r) ∧
      (E.card:ℝ) ≤ α/4 * Fintype.card (Pt) ∧
      ∀ y ∉ E, ∀ x ∈ Λ y, SignedSpan (A y) x := by
  obtain ⟨E₀,h0,Q,hQ,hv,hh⟩ := hc
  have hg' : GridBound (Delete.drop Λ E₀) r k := by
    intro i t u v s h h'
    apply hg i t u v s _ h'
    intro x hx
    obtain ⟨a,ha,hx'⟩ := mem_biUnion.mp (h hx)
    exact mem_biUnion.mpr ⟨a,ha,drop_sub _ _ _ hx'⟩
  have hs' : ∀ x, DimLE (Delete.drop Λ E₀ x) r :=
    fun x s h h' => hs x s (h.trans (drop_sub _ _ _)) h'
  obtain ⟨A,E,hA,hE,h⟩ := stable_thinning _ r k hg' hs'
  refine ⟨Delete.drop A E,E₀ ∪ E,⟨Q,hQ,hv,?_⟩,h,?_,?_,?_⟩
  · exact fun x ξ hξ => hh x ξ ((hA x).1 (drop_sub _ _ _ hξ))
  · exact fun x => (card_le_card (drop_sub _ _ _)).trans (hA x).2.1
  · rw [Fintype.card_fin] at hE
    have hc : (E.card:ℝ)*((k:ℝ)+1) ≤ 2 * n * r * (Fintype.card (Pt):ℝ) := by
      exact_mod_cast hE
    have he : (E.card:ℝ) ≤ (2*n*r:ℝ)/((k:ℝ)+1)*Fintype.card (Pt) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact hc
    apply (Nat.cast_le.mpr (card_union_le E₀ E)).trans
    rw [Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (Fintype.card (Pt)))]
  · intro y hy x hx
    have h1 : y ∉ E₀ := fun h => hy (mem_union_left _ h)
    have h2 : y ∉ E := fun h => hy (mem_union_right _ h)
    simpa only [Delete.drop,ite_eq_right h2] using (hA y).2.2 x
      (by simpa only [Delete.drop,ite_eq_right h1] using hx)

#print axioms thin
end Scales.Double.Initial
