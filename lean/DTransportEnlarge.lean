import DTransportMenu

/-! Shared menu enlargement. Even after repeated visits to an axis its core
is charged only once. The two shifts are the unwrapped and wrapped moves. -/

noncomputable section
namespace Scales.Double.Transport
open Finset Function Delete
open scoped Classical

variable {I G : Type} [DecidableEq G] [AddCommGroup G] {k H m J : ℕ}

def groups (a : Axis G k H) (h r : G) :=
  (line a r ∪ line a (h-r)) ∪ (line a (r-h) ∪ line a (-r))

theorem bridges_eq (a : Axis G k H) (h r : G) :
    bridges a h r = groups a h r ∪ core a := by
  ext
  simp only [bridges,pair,groups,mem_union]
  tauto

theorem card_groups (a : Axis G k H) (h r : G) :
    (groups a h r).card ≤ 4*ell k H := by
  apply (card_union_le _ _).trans
  have h1 := (card_union_le _ _).trans (Nat.add_le_add (card_line a r) (card_line a (h-r)))
  have h2 := (card_union_le _ _).trans (Nat.add_le_add (card_line a (r-h)) (card_line a (-r)))
  omega

def extra (a : Axis G k H) (h : Bool → G) (r : Fin m → G) :=
  univ.biUnion fun j => univ.biUnion fun u => groups a (h u) (r j)

theorem card_extra (a : Axis G k H) (h : Bool → G) (r : Fin m → G) :
    (extra a h r).card ≤ 8*m*ell k H := by
  apply card_biUnion_le.trans
  apply le_trans (sum_le_sum (fun j _ => card_biUnion_le.trans
    (sum_le_sum fun u _ => card_groups a (h u) (r j))))
  simp
  exact le_of_eq (by ring)

def Within (A : Offsets I G k H) (C₀ C : Menu I G) (m t : ℕ) : Prop :=
  ∀ i, (C i ∪ core (A i)).card ≤ (C₀ i).card + ell k H ^ 3 + 8*t*m*ell k H

theorem within_zero (A : Offsets I G k H) (C : Menu I G) (m : ℕ) : Within A C C m 0 := by
  intro i
  simp only [mul_zero,zero_mul,add_zero]
  exact (card_union_le _ _).trans (Nat.add_le_add_left (card_core _) _)

variable [DecidableEq I] {A : Offsets I G k H} {C₀ C : Menu I G} {i : I}
  {h : Bool → G} {r : Fin m → G}

def enlarge (A : Offsets I G k H) (C : Menu I G) (i : I) (h : Bool → G) (r : Fin m → G) :=
  update C i ((C i ∪ core (A i)) ∪ extra (A i) h r)

theorem enlarge_sub (j : I) : C j ⊆ enlarge A C i h r j := by
  by_cases he : j = i
  · subst j
    rw [enlarge,update_self]
    exact subset_union_left.trans subset_union_left
  · simp [enlarge,he]

theorem bridges_sub (u : Bool) (j : Fin m) :
    bridges (A i) (h u) (r j) ⊆ enlarge A C i h r i := by
  rw [bridges_eq, enlarge, update_self]
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,
      mem_biUnion.mpr ⟨u,mem_univ _,hx⟩⟩)
  · exact mem_union_left _ (mem_union_right _ hx)

theorem Within.succ {t : ℕ} (hw : Within A C₀ C m t) :
    Within A C₀ (enlarge A C i h r) m (t+1) := by
  intro j
  rw [show 8*(t+1)*m*ell k H = 8*t*m*ell k H + 8*m*ell k H by ring, ← add_assoc]
  by_cases he : j = i
  · subst j
    rw [enlarge,update_self,union_eq_left.mpr (subset_union_right.trans subset_union_left)]
    exact (card_union_le _ _).trans (Nat.add_le_add (hw i) (card_extra _ _ _))
  · rw [enlarge,update_of_ne he]
    exact (hw j).trans (Nat.le_add_right _ _)

theorem Within.count [Fintype I] {t : ℕ} (hw : Within A C₀ C m t) (ht : t ≤ J) :
    (keys C).card ≤ ∏ i, (1 + (C₀ i).card + ell k H ^ 3 + 8*J*m*ell k H) := by
  rw [card_keys]
  apply prod_le_prod
  intro i _
  have hle := (card_le_card (subset_union_left : C i ⊆ C i ∪ core (A i))).trans (hw i)
  have hstep := Nat.mul_le_mul_right (ell k H) (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 8 ht))
  omega

end Scales.Double.Transport
