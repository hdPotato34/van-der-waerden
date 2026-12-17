import DTransportRecover

/-! Every new packet is a child of an earlier one. Test all path vertices
against the same newly sampled bridges before using any move. -/

noncomputable section
namespace Scales.Double.Transport
open Finset Function Delete
open scoped Classical

variable {I G : Type} [DecidableEq I] [DecidableEq G] [Fintype I] [AddCommGroup G]
  [Fintype G] {k H m : ℕ} {D : (I → G) → Finset G} {A : Offsets I G k H}
  {b η : ℝ} {C : Menu I G} {w : Key I G} {i : I}
  {t : I → G} {h : Bool → G} {r : Fin m → G}

theorem all_enlarged (hg : AllGood D A b η C t)
    (ht : ∀ a ∈ (keys C).filter (fun a => i ∈ free a),
      ∀ j u, ChildrenGood D A b η (free a) i (loc a t) (h u) (r j)) :
    AllGood D A b η (enlarge A C i h r) t := by
  intro w hw
  have ho : ∀ j, j ≠ i → enlarge A C i h r j ⊆ C j := by
    intro j hj
    simp [enlarge,hj]
  by_cases hw' : w ∈ keys C
  · exact hg w hw'
  let a := update w i none
  have ha : a ∈ keys C := unpin_key hw ho
  have hi : i ∈ free a := mem_free.mpr (update_self _ _ _)
  have hp : ∃ z, w i = some z ∧ z ∉ C i := by
    by_contra! hn
    apply hw'
    apply mem_keys.mpr
    intro j x hx
    by_cases hj : j = i
    · subst j
      exact hn x hx
    · exact ho j hj (mem_keys.mp hw j x hx)
  obtain ⟨z,hz,hn⟩ := hp
  have he : update a i (some z) = w := by rw [show a = _ from rfl,update_idem,← hz,update_eq_self]
  have hgood : Good D A b η ((free a).erase i) (update (loc a t) i z) := by
    have hx := mem_keys.mp hw i z hz
    rw [enlarge,update_self] at hx
    rcases mem_union.mp hx with hx | hx
    · exact (hg a ha).fixed hi ((mem_union.mp hx).resolve_left hn)
    · obtain ⟨j,_,hx⟩ := mem_biUnion.mp hx
      obtain ⟨u,_,hx⟩ := mem_biUnion.mp hx
      apply ht a (mem_filter.mpr ⟨ha,hi⟩) j u
      rw [bridges_eq]
      exact mem_union_left _ hx
  rwa [← free_pin a i z, ← loc_pin, he] at hgood

theorem enlarge_chance (hη : 0 ≤ η) (hg : AllGood D A b η C t) (i : I) (h : Bool → G)
    (m : ℕ) :
    miss (fun r : Fin m → G => AllGood D A b η (enlarge A C i h r) t) ≤
      (keys C).card * (8*m*η) := by
  let s := (keys C).filter fun a => i ∈ free a
  have hm := miss_forall s
    (fun a (r : Fin m → G) => ∀ j u, ChildrenGood D A b η (free a) i (loc a t) (h u) (r j))
    (fun a ha => miss_each (miss_all (fun u z => ChildrenGood D A b η (free a) i (loc a t)
      (h u) z) (fun u => children_bound (hg a (mem_filter.mp ha).1) (mem_filter.mp ha).2 (h u))) m)
  refine le_trans (miss_mono fun r ht => all_enlarged hg ht) (hm.trans ?_)
  rw [Fintype.card_bool, Nat.cast_ofNat, show (m:ℝ)*(2*(4*η)) = 8*m*η by ring]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

def loss (J m : ℕ) (Q η : ℝ) := Q * ((4/100:ℝ)^m + 8*(J+1)*m*η)

/-- A single fresh batch, conditional on previous success. No independence
between the recovery event and any of the child tests is assumed. -/
theorem step_chance {J l : ℕ} (ht : l < J) (x : ℕ → I → G) (hb : 1 ≤ b)
    (hη : 0 ≤ η) (hg : ∀ j ≤ J, AllGood D A b η C (x j))
    (hm : x (l+1) = x l ∨ ∃ u, x (l+1) = move (x l) i (h u))
    {Q : ℝ} (hq : ((keys C).card:ℝ) ≤ Q) (m : ℕ) :
    miss (fun r : Fin m → G =>
      Recovered D A b C (enlarge A C i h r) (x l) (x (l+1)) ∧
      ∀ j ≤ J, AllGood D A b η (enlarge A C i h r) (x j)) ≤ loss J m Q η := by
  have hh := recover_chance (m := m) hb hm (hg l ht.le) (hg (l+1) ht)
  have hf := miss_forall (range (J+1))
    (fun j (r : Fin m → G) => AllGood D A b η (enlarge A C i h r) (x j))
    (fun j hj => enlarge_chance hη (hg j (Nat.le_of_lt_succ (mem_range.mp hj))) i h m)
  simp only [card_range,mem_range,Nat.lt_succ_iff,Nat.cast_add,Nat.cast_one] at hf
  apply (miss_and_le hh hf).trans
  unfold loss
  apply le_trans _ (mul_le_mul_of_nonneg_right hq (by positivity))
  exact le_of_eq (by ring)

#print axioms step_chance

end Scales.Double.Transport
