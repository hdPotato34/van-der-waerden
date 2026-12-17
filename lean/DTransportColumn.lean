import DTransportRecover
import DTransportMoves

/-! Stable ordering of packet entries. The numerical list at each base point
can have repetitions or zero padding. The offset and entry labels stay fixed
when making face restrictions or changing the physical point. -/

noncomputable section
namespace Scales.Double.Transport
open Finset Function Delete
open scoped Classical

variable {I G F R : Type} [DecidableEq I] [DecidableEq G] [Fintype I] [AddCommGroup G]
  {k H : ℕ} {D : (I → G) → Finset G} {A : Offsets I G k H}
  {b : ℝ} {C C' : Menu I G} {w : Key I G} {t t' : I → G}

structure Lists (s : Finset G) (L : F → G) : Prop where
  covers : ∀ x ∈ s, ∃ i, L i = x
  valid : ∀ i, L i = 0 ∨ L i ∈ s

abbrev Position (I F : Type) (k H : ℕ) := (I → Slot k H) × F

omit [DecidableEq G] [AddCommGroup G] in
theorem card_position (I F : Type) [DecidableEq I] [Fintype I] [Fintype F] (k H : ℕ) :
    Fintype.card (Position I F k H) = Fintype.card F * ell k H ^ Fintype.card I := by
  rw [Fintype.card_prod,Fintype.card_fun,card_slot,mul_comm]

def vector (L : (I → G) → F → G) (A : Offsets I G k H)
    (w : Key I G) (t : I → G) (j : Position I F k H) : G :=
  if j.1 ∈ choices (free w) k H then L (shifted A j.1 (loc w t)) j.2 else 0

theorem lists_vector {L : (I → G) → F → G} (hL : ∀ u, Lists (D u) (L u)) :
    Lists (values D A w t) (vector L A w t) where
  covers x hx := by
    obtain ⟨f,hf,hx⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj⟩ := (hL _).covers x hx
    exact ⟨(f,j),by simpa [vector,hf] using hj⟩
  valid j := by
    unfold vector
    split
    · exact ((hL _).valid _).imp_right fun hx => mem_biUnion.mpr ⟨j.1,‹_›,hx⟩
    · exact Or.inl rfl

abbrev Aux (R : Type) (C : Menu I G) (w : Key I G) := ↥(auxKeys C w) × R

def column (V : Key I G → (I → G) → R → G) (C : Menu I G) (w : Key I G)
    (t : I → G) (j : Aux R C w) : G := V j.1.val t j.2

variable {V : Key I G → (I → G) → R → G}

theorem lists_column (hV : ∀ a s, Lists (values D A a s) (V a s)) :
    Lists (auxSet D A C w t) (column V C w t) where
  covers x hx := by
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj⟩ := (hV a t).covers x hx
    exact ⟨(⟨a,ha⟩,j),hj⟩
  valid j := ((hV j.1.val t).valid j.2).imp_right fun hx =>
    mem_biUnion.mpr ⟨_,j.1.property,hx⟩

omit [DecidableEq G] in
private theorem padded {s : Finset G} {x : G} (h : x = 0 ∨ x ∈ s)
    {u : Finset G} {B : ℝ} (hb : 0 ≤ B) (hu : ∀ z ∈ s, Budget B u z) :
    Budget B u x := by
  rcases h with rfl | hx
  · exact ⟨fun _ => 0, by simpa using hb, by simp⟩
  · exact hu x hx

/-- A successful step gives actual matrices for the ordered primary vector
and the old auxiliary column. The auxiliary column can be empty. -/
theorem Recovered.step [Fintype R] (hr : Recovered D A b C C' t t')
    (hV : ∀ a s, Lists (values D A a s) (V a s)) (hw : w ∈ keys C)
    (hs : ∀ i, C i ⊆ C' i) :
    Step (b^2) (V w t) (column V C w t) (V w t') (column V C' w t') := by
  have hc := lists_column (C := C') (w := w) (t := t') hV
  apply step_of_budget
  · intro j
    refine ⟨_,padded ((hV w t').valid j) (sq_nonneg _) (hr w hw).1,?_⟩
    intro x hx
    exact (mem_union.mp hx).imp ((hV w t).covers x) (hc.covers x)
  · intro j
    have ha := (mem_filter.mp j.1.property).1
    have h := padded ((hV j.1.val t).valid j.2) (sq_nonneg _) (hr _ ha).2
    exact ⟨_,h.mono (aux_mono j.1.property hs),hc.covers⟩

#print axioms Recovered.step

end Scales.Double.Transport
