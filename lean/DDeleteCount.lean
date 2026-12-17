import DDeleteRank

/-!
Finite deletion by charging marked cells against the sum of grid ranks.
A marked cell is the unique occurrence of its input in that grid. The charge
is assessed on the current lists and the stopping condition on the final lists.
-/

noncomputable section
namespace Scales.Double.Delete
open Finset
open scoped Classical

variable {X I C Ω G : Type} [AddCommGroup G] [DecidableEq X] [DecidableEq G]
  [Fintype C] [DecidableEq C]

def others (A : X → Finset G) (g : C → X) (c : C) :=
  (univ.erase c).biUnion fun b => A (g b)

def Failed (A : X → Finset G) (g : C → X) (c : C) : Prop :=
  ∃ x ∈ A (g c), ¬ SignedSpan (others A g c) x

def marks (A : X → Finset G) (g : C → X) (t : X) :=
  (univ.filter fun c => g c = t ∧ Failed A g c).card

def pool (A : X → Finset G) (g : C → X) := univ.biUnion fun c => A (g c)

/- Distinguishing a second occurrence would immediately represent the target. -/
omit [DecidableEq X] in
theorem Failed.unique {A : X → Finset G} {g : C → X} {c b : C}
    (h : Failed A g c) (he : g b = g c) : b = c := by
  obtain ⟨x,hx,hn⟩ := h
  by_contra hb
  exact hn (signedSpan_of_mem
    (mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨hb,mem_univ _⟩,he.symm ▸ hx⟩))

/-- One-step charge for any thinning which empties the deleted input. -/
theorem grid_charge {A B : X → Finset G} {t : X}
    (hBA : ∀ u, B u ⊆ A u) (ht : B t = ∅) (g : C → X) :
    rank (pool B g) + marks A g t ≤ rank (pool A g) := by
  have hsub : pool B g ⊆ pool A g := by
    intro x hx
    obtain ⟨c,hc,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨c,hc,hBA _ hx⟩
  let w := univ.filter fun c => g c = t ∧ Failed A g c
  rcases w.eq_empty_or_nonempty with h | ⟨c,hc⟩
  · change rank _ + w.card ≤ _
    rw [h,card_empty,add_zero]
    exact rank_mono hsub
  obtain ⟨_,he,hf⟩ := mem_filter.mp hc
  have hw : w = {c} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr hc)
    intro b hb
    exact mem_singleton.mpr (hf.unique ((mem_filter.mp hb).2.1.trans he.symm))
  have hrest : pool B g ⊆ others A g c := by
    intro x hx
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    have hne : b ≠ c := by
      rintro rfl
      simp [he,ht] at hx
    exact mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨hne,hb⟩,hBA _ hx⟩
  obtain ⟨x,hx,hn⟩ := hf
  change rank _ + w.card ≤ _
  rw [hw,card_singleton]
  exact rank_step hsub (mem_biUnion.mpr ⟨c,mem_univ _,hx⟩) (fun h => hn (h.mono hrest))

variable [Fintype I] [Fintype Ω]

def energy (A : X → Finset G) (g : I → Ω → C → X) :=
  ∑ i, ∑ ω, rank (pool A (g i ω))

omit [DecidableEq C] [DecidableEq X] in
theorem energy_le {A : X → Finset G} {g : I → Ω → C → X} {d : ℕ}
    (h : ∀ i ω, DimLE (pool A (g i ω)) d) :
    energy A g ≤ Fintype.card I * Fintype.card Ω * d := by
  calc
    _ ≤ ∑ _i : I, ∑ _ω : Ω, d := sum_le_sum fun i _ =>
      sum_le_sum fun ω _ => rank_le (h i ω)
    _ = _ := by simp [mul_assoc]

theorem charge {A B : X → Finset G} {g : I → Ω → C → X} {t : X}
    (hBA : ∀ u, B u ⊆ A u) (ht : B t = ∅) (i : I) :
    energy B g + (∑ ω, marks A (g i ω) t) ≤ energy A g := by
  have hle : (∑ ω, marks A (g i ω) t) ≤ ∑ j, ∑ ω, marks A (g j ω) t :=
    single_le_sum (f := fun j => ∑ ω, marks A (g j ω) t)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  apply (Nat.add_le_add_left hle _).trans
  unfold energy
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => grid_charge hBA ht _

variable [Fintype X]

def drop (A : X → Finset G) (E : Finset X) : X → Finset G :=
  fun t => if t ∈ E then ∅ else A t

/-- The exact counting form. A cell sampled uniformly in a uniform grid,
conditioned to contain t, has failure probability at most one half whenever
its unconditional input is uniform. -/
theorem delete_count (A : X → Finset G) (g : I → Ω → C → X) :
    ∃ E : Finset X,
      E.card * (Fintype.card Ω * Fintype.card C) ≤ 2 * Fintype.card X * energy A g ∧
      ∀ i t, 2 * Fintype.card X * (∑ ω, marks (drop A E) (g i ω) t) ≤
        Fintype.card Ω * Fintype.card C := by
  let a := 2 * Fintype.card X
  let b := Fintype.card Ω * Fintype.card C
  let w := univ.filter fun E : Finset X =>
    E.card * b + a * energy (drop A E) g ≤ a * energy A g
  have hw : w.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simp [show drop A ∅ = A by ext; simp [drop]]
  obtain ⟨E,hE,hmax⟩ := exists_max_image w Finset.card hw
  have h := (mem_filter.mp hE).2
  refine ⟨E,(Nat.le_add_right _ _).trans h,?_⟩
  intro i t
  by_cases ht : t ∈ E
  · have hm (ω : Ω) : marks (drop A E) (g i ω) t = 0 := by
      unfold marks
      rw [card_eq_zero,filter_eq_empty_iff]
      rintro c _ ⟨he,x,hx,_⟩
      simp [drop,he,ht] at hx
    simp [hm]
  by_contra! hb
  have hBA (u : X) : drop A (insert t E) u ⊆ drop A E u := by
    by_cases hu : u = t <;> simp [drop,hu]
  have hc := charge (g := g) hBA (t := t) (by simp [drop]) i
  have hi : insert t E ∈ w := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [card_insert_of_notMem ht,add_mul,one_mul,add_assoc,add_comm b]
    apply le_trans _ h
    apply Nat.add_le_add_left
    apply le_trans (Nat.add_le_add_left hb.le _)
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ hc
  have hh := hmax _ hi
  rw [card_insert_of_notMem ht] at hh
  omega

end Scales.Double.Delete
