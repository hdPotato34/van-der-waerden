import DPacketEstimate

/-! Composition of the two tests at a bridge. The smaller, directional
support records which two of the four translated groups are used. -/
noncomputable section
namespace Scales.Double.Delete
open Finset Function
open scoped Classical BigOperators

variable {I G : Type} [DecidableEq I] [AddCommGroup G] [DecidableEq G]
  [Fintype I] {k H : ℕ} {D : (I → G) → Finset G} {A : Offsets I G k H}
  {S : Finset I} {i : I} {t : I → G} {x y z h r : G} {b : ℝ}

def pair (a : Axis G k H) (r s : G) := (line a r ∪ line a s) ∪ core a

def bridges (a : Axis G k H) (h r : G) := pair a r (h-r) ∪ pair a (r-h) (-r)

theorem bridges_card (a : Axis G k H) (h r : G) :
    (bridges a h r).card ≤ ell k H ^ 3 + 4*ell k H := by
  have he : bridges a h r = ((line a r ∪ line a (h-r)) ∪
      (line a (r-h) ∪ line a (-r))) ∪ core a := by
    ext
    simp only [bridges,pair,mem_union]
    tauto
  rw [he]
  apply (card_union_le _ _).trans
  apply le_trans (Nat.add_le_add (card_union_le _ _) (card_core _))
  have h1 := (card_union_le _ _).trans (Nat.add_le_add (card_line a r) (card_line a (h-r)))
  have h2 := (card_union_le _ _).trans (Nat.add_le_add (card_line a (r-h)) (card_line a (-r)))
  omega

theorem children_mono {W V : Finset G} (h : W ⊆ V) :
    children D A S i t W ⊆ children D A S i t V := by
  intro x hx
  obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨a,h ha,hx⟩

theorem Relation.compose (hp : Relation D A b S i t x y)
    (hq : Relation D A b S i t (x+y) z) (hb : 1 ≤ b) :
    ∀ w ∈ packet D A S (update t i (x+y+z)), Budget (b^2)
      (packet D A S (update t i x) ∪ children D A S i t (pair (A i) y z)) w := by
  intro w hw
  rw [sq]
  refine (hq w hw).subst ?_ (zero_le_one.trans hb)
  intro a ha
  rcases mem_union.mp ha with ha | ha
  · apply (hp a ha).mono
    exact union_subset_union Subset.rfl (children_mono
      (union_subset_union subset_union_left Subset.rfl))
  · apply Budget.of_mem _ hb
    exact mem_union_right _ (children_mono (union_subset_union subset_union_right Subset.rfl) ha)

def move (t : I → G) (i : I) (h : G) := update t i (t i+h)

def Both (D : (I → G) → Finset G) (A : Offsets I G k H) (b : ℝ)
    (S : Finset I) (i : I) (t : I → G) (h r : G) : Prop :=
  (∀ w ∈ packet D A S (move t i h), Budget (b^2)
    (packet D A S t ∪ children D A S i t (pair (A i) r (h-r))) w) ∧
  (∀ w ∈ packet D A S t, Budget (b^2)
    (packet D A S (move t i h) ∪ children D A S i t (pair (A i) (r-h) (-r))) w)

theorem both_of_tests (hb : 1 ≤ b) (h1 : Relation D A b S i t (t i) r)
    (h2 : Relation D A b S i t (t i+r) (-r))
    (h3 : Relation D A b S i (move t i h) (move t i h i) (r-h))
    (h4 : Relation D A b S i (move t i h) (move t i h i+(r-h)) (-(r-h))) :
    Both D A b S i t h r := by
  have he : t i+h+(r-h) = t i+r := by abel
  simp only [move,relation_update,update_self,he,neg_sub] at h3 h4
  constructor
  · have hf := h1.compose h4 hb
    rw [show t i+r+(h-r) = t i+h by abel,update_eq_self] at hf
    exact hf
  · rw [← he] at h2
    have hf := h3.compose h2 hb
    rw [he,add_neg_cancel_right,update_eq_self] at hf
    exact hf

theorem Both.common (hc : Both D A b S i t h r) :
    (∀ w ∈ packet D A S (move t i h), Budget (b^2)
      (packet D A S t ∪ children D A S i t (bridges (A i) h r)) w) ∧
    (∀ w ∈ packet D A S t, Budget (b^2)
      (packet D A S (move t i h) ∪ children D A S i t (bridges (A i) h r)) w) :=
  ⟨fun w hw => (hc.1 w hw).mono (union_subset_union Subset.rfl
     (children_mono subset_union_left)),
   fun w hw => (hc.2 w hw).mono (union_subset_union Subset.rfl
     (children_mono subset_union_right))⟩

end Scales.Double.Delete
