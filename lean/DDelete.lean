import DDeleteGrid

/-!
# Single stable deletion on a finite abelian group

This is the deletion argument in papers/upper/packets.tex with m = k + 1. Both probability statements
are exact cardinality inequalities. The lists may be empty, and the argument
also works for m = 1. No bound on the number of entries is needed here.
-/
noncomputable section
namespace Scales.Double.Delete
open Finset
open scoped Classical

variable {I G : Type} [DecidableEq I] [AddCommGroup G] [DecidableEq G]
  [Fintype G] [Fintype I]

/-- Condition (1) on every line, including grids with repeated nodes. -/
def GridBound (A : (I → G) → Finset G) (R k : ℕ) : Prop :=
  ∀ i t (u v : Fin (k+1) → G), DimLE (pool A (grid i t u v)) (R * (k+1))

/-- Failure of (2) in at most half the draws of the 2k fresh nodes. -/
def Stable (D : (I → G) → Finset G) (k : ℕ) : Prop :=
  ∀ i t (u v : G), v - u = t i →
    2 * (univ.filter fun z : Draw G k => Failed D (pinned i t u v z) (0,0)).card ≤
      Fintype.card (Draw G k)

omit [Fintype I] in
theorem Stable.success {D : (I → G) → Finset G} {k : ℕ}
    (h : Stable D k) (i : I) (t : I → G) (u v : G) (he : v - u = t i) :
    Fintype.card (Draw G k) ≤ 2 * (univ.filter fun z : Draw G k =>
      ∀ x ∈ D t, SignedSpan (others D (pinned i t u v z) (0,0)) x).card := by
  have hp (z : Draw G k) : pinned i t u v z (0,0) = t := by
    simp [pinned,grid,he]
  let P := fun z : Draw G k => Failed D (pinned i t u v z) (0,0)
  have hh := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ] at hh
  have hf := h i t u v he
  have hq : (univ.filter fun z => ¬P z) = (univ.filter fun z : Draw G k =>
      ∀ x ∈ D t, SignedSpan (others D (pinned i t u v z) (0,0)) x) := by
    ext z
    simp [P,Failed,hp]
  rw [← hq]
  change 2 * (univ.filter P).card ≤ _ at hf
  omega

/-- The exceptional set has density at most 2 |I| R / m, and every pinned
test uses the same final family at both the origin and all other cells. -/
theorem stable_deletion (A : (I → G) → Finset G) (R k : ℕ) (hd : GridBound A R k) :
    ∃ E : Finset (I → G), E.card * (k+1) ≤ 2 * Fintype.card I * R * Fintype.card (I → G) ∧
      Stable (drop A E) k := by
  have h (i : I) (w : (I → G) × Draw G k) :
      DimLE (pool A (centered i w)) (R * (k+1)) := by
    have he : centered i w =
        grid i w.1 (pad w.2.1) (fun j => w.1 i + pad w.2.2 j) := rfl
    rw [he]
    exact hd _ _ _ _
  obtain ⟨E,hE,hf⟩ := delete_rooted A centered (0,0) (R * (k+1)) centered_rooted h
  refine ⟨E,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin] at hE
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
    calc
      _ = E.card * ((k+1) * (k+1)) := by ring
      _ ≤ _ := hE
      _ = _ := by ring
  · intro i t u v he
    apply le_trans _ (hf i t)
    apply Nat.mul_le_mul_left
    apply le_of_eq
    rw [card_filter,card_filter]
    symm
    refine Fintype.sum_equiv (translate u v) _ _ fun z => ?_
    rw [centered_pinned i t he]

/-- If only dissociated size was bounded for each original list, choose
one short sublist per input before performing the single deletion. -/
theorem stable_thinning (A : (I → G) → Finset G) (R k : ℕ)
    (hd : GridBound A R k) (hl : ∀ t, DimLE (A t) R) :
    ∃ (B : (I → G) → Finset G) (E : Finset (I → G)),
      (∀ t, B t ⊆ A t ∧ (B t).card ≤ R ∧ ∀ x ∈ A t, SignedSpan (B t) x) ∧
      E.card * (k+1) ≤ 2 * Fintype.card I * R * Fintype.card (I → G) ∧
      Stable (drop B E) k := by
  let B := fun t => basis (A t)
  have hb : GridBound B R k := by
    intro i t u v s hs h
    refine hd i t u v s ?_ h
    intro x hx
    obtain ⟨c,hc,hx'⟩ := mem_biUnion.mp (hs hx)
    exact mem_biUnion.mpr ⟨c,hc,(basis_spec _).1 hx'⟩
  obtain ⟨E,hE,he⟩ := stable_deletion B R k hb
  exact ⟨B,E,fun t => ⟨(basis_spec _).1,rank_le (hl t),fun _ => basis_spans _⟩,hE,he⟩

#print axioms stable_deletion
#print axioms Stable.success
#print axioms stable_thinning

end Scales.Double.Delete
