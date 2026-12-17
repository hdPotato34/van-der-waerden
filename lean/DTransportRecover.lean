import DTransportEnlarge

/-! Recovery uses a proper subface at the destination, including for the
backward substitution of entries in old auxiliary packets. -/

noncomputable section
namespace Scales.Double.Transport
open Finset Function Delete
open scoped Classical

variable {I G : Type} [DecidableEq I] [DecidableEq G] [Fintype I] [AddCommGroup G]
  {k H m : ℕ} {D : (I → G) → Finset G} {A : Offsets I G k H}
  {b η : ℝ} {C C' : Menu I G} {w : Key I G} {i : I}
  {t t' : I → G} {h : Bool → G} {r : Fin m → G}

def auxKeys (C : Menu I G) (w : Key I G) := (keys C).filter fun a => free a ⊂ free w

def auxSet (D : (I → G) → Finset G) (A : Offsets I G k H)
    (C : Menu I G) (w : Key I G) (t : I → G) :=
  (auxKeys C w).biUnion fun a => values D A a t

def Recover (D : (I → G) → Finset G) (A : Offsets I G k H)
    (b : ℝ) (C' : Menu I G) (w : Key I G) (t t' : I → G) : Prop :=
  (∀ x ∈ values D A w t', Budget (b^2) (values D A w t ∪ auxSet D A C' w t') x) ∧
  (∀ x ∈ values D A w t, Budget (b^2) (values D A w t' ∪ auxSet D A C' w t') x)

def Recovered (D : (I → G) → Finset G) (A : Offsets I G k H)
    (b : ℝ) (C C' : Menu I G) (t t' : I → G) : Prop :=
  ∀ w ∈ keys C, Recover D A b C' w t t'

theorem recover_hold (hb : 1 ≤ b) (he : loc w t' = loc w t) :
    Recover D A b C' w t t' := by
  unfold Recover values
  rw [he]
  exact ⟨fun _ hx => Budget.of_mem (mem_union_left _ hx) (one_le_pow₀ hb),
    fun _ hx => Budget.of_mem (mem_union_left _ hx) (one_le_pow₀ hb)⟩

theorem aux_mono {a : Key I G} (ha : a ∈ auxKeys C w)
    (hs : ∀ i, C i ⊆ C' i) :
    values D A a t ∪ auxSet D A C' a t ⊆ auxSet D A C' w t := by
  obtain ⟨ha,hle⟩ := mem_filter.mp ha
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨keys_mono hs ha,hle⟩,hx⟩
  · obtain ⟨d,hd,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hd,hle'⟩ := mem_filter.mp hd
    exact mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hd,hle'.trans hle⟩,hx⟩

theorem recover_move {u : Bool} {j : Fin m} (hw : w ∈ keys C) (hi : i ∈ free w)
    (ht : t' = move t i (h u))
    (hm : Both D A b (free w) i (loc w t) (h u) (r j)) :
    Recover D A b (enlarge A C i h r) w t t' := by
  subst t'
  have hf : children D A (free w) i (loc w t) (bridges (A i) (h u) (r j)) ⊆
      auxSet D A (enlarge A C i h r) w (move t i (h u)) := by
    intro x hx
    obtain ⟨z,hz,hx⟩ := mem_biUnion.mp hx
    refine mem_biUnion.mpr ⟨update w i (some z), mem_filter.mpr
      ⟨pin_key (keys_mono enlarge_sub hw) (bridges_sub u j hz), ?_⟩, ?_⟩
    · rw [free_pin]
      exact erase_ssubset hi
    · rw [values,free_pin,loc_pin,loc_move w t i _ hi,move,update_idem]
      exact hx
  unfold Recover values
  rw [loc_move w t i _ hi]
  exact ⟨fun x hx => (hm.common.1 x hx).mono (union_subset_union Subset.rfl hf),
    fun x hx => (hm.common.2 x hx).mono (union_subset_union Subset.rfl hf)⟩

variable [Fintype G]

theorem recover_chance (hb : 1 ≤ b) (ht : t' = t ∨ ∃ u, t' = move t i (h u))
    (hg : AllGood D A b η C t) (hg' : AllGood D A b η C t') :
    miss (fun r : Fin m → G => Recovered D A b C (enlarge A C i h r) t t') ≤
      (keys C).card * (4/100:ℝ)^m := by
  refine miss_forall (keys C)
    (fun w (r : Fin m → G) => Recover D A b (enlarge A C i h r) w t t') ?_
  intro w hw
  by_cases he : loc w t' = loc w t
  · have hh (r : Fin m → G) : Recover D A b (enlarge A C i h r) w t t' :=
      recover_hold hb he
    simp [miss,reject,hh]
    positivity
  rcases ht with rfl | ⟨u,rfl⟩
  · exact (he rfl).elim
  have hi : i ∈ free w := by_contra fun hi => he (loc_stay w t i _ hi)
  have hg'' := hg' w hw
  rw [loc_move _ _ _ _ hi] at hg''
  have hm := miss_iid (by norm_num) (both_bound (hg w hw) hg'' hi hb) m
  exact (miss_mono fun r ⟨j,hj⟩ => recover_move hw hi rfl hj).trans hm

#print axioms recover_chance

end Scales.Double.Transport
