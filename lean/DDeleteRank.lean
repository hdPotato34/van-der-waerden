import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
Signed sums and dissociated size for the single deletion in packet-transport §1.
The rank of each grid records how many independent witnesses one can still choose.
-/

noncomputable section
namespace Scales.Double.Delete
open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] {s t : Finset G} {x : G}

/-- Overlap cancels, so the two subsets encode coefficients in {-1,0,1}. -/
def SignedSpan (s : Finset G) (x : G) : Prop :=
  ∃ p ⊆ s, ∃ q ⊆ s, x = (∑ a ∈ p, a) - ∑ a ∈ q, a

/-- Distinct subset sums, equivalently no nontrivial signed zero sum. -/
def Dissociated (s : Finset G) : Prop :=
  ∀ p ⊆ s, ∀ q ⊆ s, (∑ a ∈ p, a) = (∑ a ∈ q, a) → p = q

def DimLE (s : Finset G) (d : ℕ) : Prop :=
  ∀ t ⊆ s, Dissociated t → t.card ≤ d

theorem SignedSpan.mono (h : SignedSpan s x) (hst : s ⊆ t) : SignedSpan t x := by
  obtain ⟨p,hp,q,hq,e⟩ := h
  exact ⟨p,hp.trans hst,q,hq.trans hst,e⟩

theorem signedSpan_of_mem (h : x ∈ s) : SignedSpan s x :=
  ⟨{x}, singleton_subset_iff.mpr h, ∅, empty_subset _, by simp⟩

variable [DecidableEq G]

theorem Dissociated.insert_of_not_span (hs : Dissociated s) (hx : ¬ SignedSpan s x) :
    Dissociated (insert x s) := by
  intro p hp q hq e
  by_cases a : x ∈ p
  · by_cases b : x ∈ q
    · have he : p.erase x = q.erase x :=
        hs _ (subset_insert_iff.mp hp) _ (subset_insert_iff.mp hq)
          (by rw [sum_erase_eq_sub a, sum_erase_eq_sub b, e])
      rw [← insert_erase a, he, insert_erase b]
    · exact (hx ⟨q, (subset_insert_iff_of_notMem b).mp hq,
        p.erase x, subset_insert_iff.mp hp,
        eq_sub_of_add_eq ((add_sum_erase p id a).trans e)⟩).elim
  · by_cases b : x ∈ q
    · exact (hx ⟨p, (subset_insert_iff_of_notMem a).mp hp,
        q.erase x, subset_insert_iff.mp hq,
        eq_sub_of_add_eq ((add_sum_erase q id b).trans e.symm)⟩).elim
    · exact hs _ ((subset_insert_iff_of_notMem a).mp hp) _
        ((subset_insert_iff_of_notMem b).mp hq) e

omit [DecidableEq G] in
theorem exists_largest (s : Finset G) :
    ∃ t ⊆ s, Dissociated t ∧ DimLE s t.card := by
  let w := s.powerset.filter Dissociated
  have hw : w.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by
    simp [Dissociated]⟩⟩
  obtain ⟨t,ht,hm⟩ := exists_max_image w Finset.card hw
  exact ⟨t,mem_powerset.mp (mem_filter.mp ht).1,(mem_filter.mp ht).2,
    fun u hu hd => hm u (mem_filter.mpr ⟨mem_powerset.mpr hu,hd⟩)⟩

def basis (s : Finset G) := Classical.choose (exists_largest s)
def rank (s : Finset G) := (basis s).card

omit [DecidableEq G] in
theorem basis_spec (s : Finset G) : basis s ⊆ s ∧ Dissociated (basis s) ∧ DimLE s (rank s) :=
  Classical.choose_spec (exists_largest s)

omit [DecidableEq G] in
theorem rank_le {d : ℕ} (h : DimLE s d) : rank s ≤ d :=
  h _ (basis_spec s).1 (basis_spec s).2.1

omit [DecidableEq G] in
theorem rank_mono (h : t ⊆ s) : rank t ≤ rank s :=
  (basis_spec s).2.2 _ ((basis_spec t).1.trans h) (basis_spec t).2.1

/-- A failing cell supplies one new independent witness beyond all later lists. -/
theorem rank_step (h : t ⊆ s) (hx : x ∈ s) (hn : ¬ SignedSpan t x) :
    rank t + 1 ≤ rank s := by
  have hn' : ¬ SignedSpan (basis t) x := fun he => hn (he.mono (basis_spec t).1)
  have hb := (basis_spec s).2.2 (insert x (basis t))
    (insert_subset hx ((basis_spec t).1.trans h))
    ((basis_spec t).2.1.insert_of_not_span hn')
  rwa [card_insert_of_notMem (fun hx => hn' (signedSpan_of_mem hx))] at hb

/-- The optional preliminary thinning of an arbitrarily long list. -/
theorem basis_spans (s : Finset G) (hx : x ∈ s) : SignedSpan (basis s) x := by
  by_contra hn
  have h := rank_step (basis_spec s).1 hx hn
  have h' : rank s ≤ rank (basis s) :=
    (basis_spec (basis s)).2.2 _ Subset.rfl (basis_spec s).2.1
  omega

end Scales.Double.Delete
