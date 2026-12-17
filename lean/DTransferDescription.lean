import DTransferSamples
import DTransferError

/-! Build one smaller-arity description using a route code and an anchor
index on each of its edges. The count is independent of the domain size. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Function Records Transport Transport.Walk
open scoped Classical BigOperators

variable {n N U p v e M K W k H s : ℕ} [NeZero N] [NeZero U] [NeZero p] [NeZero n]
  {T R : Type} [Fintype T] [Fintype R] {L B γ β L' : ℝ}
  {d : Data n p k H T R} {C : Menu (Fin n) (ZMod p)} {o : Fin n → ZMod p}
  {Z : Finset (Index N n)} {f : Frame n N p T R} {l : Index N n}
  {P : T → Patch n p N U}

abbrev Ticket (f : Frame n N p T R) (M K : ℕ) := Code f M × (Edge n → Fin K)

omit [Fintype R] [NeZero N] [NeZero p] [NeZero U] [NeZero n] in
theorem ticket_count (hc : (f.labels.card:ℝ) ≤ exp B)
    (h : Reduction n (Fintype.card T) W U M K L B γ β L') :
    (Fintype.card (Ticket f M K):ℝ) ≤ exp L' := by
  rw [Fintype.card_prod,card_code,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin]
  push_cast
  apply le_trans _ h.choices
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)) (by positivity)

def pinned (A : AnchorTable f U M K) (a : T) (t : Ticket f M K) (j : Edge n) : ZMod p :=
  (A (a,t.1,j) (t.2 j)).val

def build (f : Frame n N p T R) (P : T → Patch n p N U) (r : Draws P M)
    (l : Index N n) (e s : ℕ) (A : AnchorTable f U M K) (a : T) (t : Ticket f M K) :=
  reduced (f.f a) s t.1.1.val.2 (fixed (itinerary P r l a t.1) e (pinned A a t)) e

omit [Fintype T] [Fintype R] [NeZero p] [NeZero N] [NeZero n] [NeZero U] in
theorem coords_update (p : ℕ) (z : Index U n) (i : Fin n) (a : ZMod U) :
    coords p (update z i a) = update (coords p z) i (a.val:ZMod p) := by
  funext j
  by_cases h : j = i <;> simp [h,coords]

theorem build_task
    (hs : Staged d C o v Z L B γ (s+1) f)
    (h : Reduction n (Fintype.card T) W U M K L B γ β L')
    (hp : ∀ a, (P a).Valid (f.f a) (f.A a) e v W β)
    (hl : Plain U e l) (he : 1 ≤ e) (hN : e*W ≤ N)
    (r : Draws P M) (A : AnchorTable f U M K) (z : Index U n)
    (hz : embed l e z ∈ Z) (a : T)
    (hm : ∃ j, Matched (P a) (f.S a) (embed l e z)
      (f.src a (embed l e z)) z (r a j))
    (ha : Accessible f P r l e A z) :
    ∃ t : Ticket f M K, Task d C (origin o v l) (v*e) a z L' s (build f P r l e s A a t) := by
  obtain ⟨c,y,hc,hquiet,hu,ht⟩ := matched_code hs hp hl he r z hz a hm
  choose idx hi using fun j => ha (a,c,j) (hu j)
  let t : Ticket f M K := (c,idx)
  let g := itinerary P r l a c
  have hh (j : Edge n) : UsableEdge (f.f a) g e
      (update (coords p z) j.2 (pinned A a t j)) j := by
    have hj := hi j
    change UsableEdge (f.f a) g e (coords p (update z j.2 (A (a,c,j) (idx j)))) j at hj
    rw [coords_update] at hj
    exact hj
  have hoff : ∀ j : Edge n, ∀ i, i ≠ j.2 → g j false i = g j true i :=
    route_off _ _ _
  have hrow : Rows c.1.val.2 (exp B / exp L) := by rw [hc]; exact hs.rows a _ hz
  have hb : B ≤ L' := by
    have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.pos n)
    exact (le_add_of_nonneg_right (log_nonneg (by linarith : 1 ≤ 4*(n:ℝ)))).trans h.rows
  refine ⟨t,?_,fixed_dom hh,?_⟩
  · rw [Nat.cast_mul]
    exact reduced_valid (hs.valid a) hrow h.nodes h.rows
  · rw [hl.physical he]
    have hi' := hs.eqn a _ hz
    rw [← hc] at hi'
    exact absorb h he hN hb (hs.valid a) hrow hi'
      (pin_eval (hs.valid a) hoff hu hh ht c.1.val.2) hquiet

theorem build_ready
    (hs : Staged d C o v Z L B γ (s+1) f)
    (h : Reduction n (Fintype.card T) W U M K L B γ β L')
    (hp : ∀ a, (P a).Valid (f.f a) (f.A a) e v W β)
    (hl : Plain U e l) (he : 1 ≤ e) (hN : e*W ≤ N)
    (r : Draws P M) (A : AnchorTable f U M K) (Y : Finset (Index U n))
    (hy : ∀ z ∈ Y, embed l e z ∈ Z)
    (hm : ∀ z ∈ Y, ∀ a, ∃ j, Matched (P a) (f.S a) (embed l e z)
      (f.src a (embed l e z)) z (r a j))
    (ha : ∀ z ∈ Y, Accessible f P r l e A z) :
    Ready d C (origin o v l) (v*e) Y L' s := by
  refine ⟨hs.avail,?_,?_⟩
  · intro z hz
    rw [hl.physical he]
    exact hs.good _ (hy z hz)
  · intro a
    have ht := fun z hz => build_task hs h hp hl he hN r A z (hy z hz) a (hm z hz a) (ha z hz)
    let dsc := build f P r l e s A a
    let desc := fun z => if hz : z ∈ Y then dsc (ht z hz).choose else f.f a
    refine ⟨desc,?_,?_⟩
    · have hsub : Y.image desc ⊆ univ.image dsc := by
        intro x hx
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨(ht z hz).choose,mem_univ _,by simp [desc,hz]⟩
      exact (Nat.cast_le.mpr ((card_le_card hsub).trans
        (card_image_le.trans_eq card_univ))).trans (ticket_count hs.count h)
    · intro z hz
      simp only [desc,dite_eq_left hz]
      exact (ht z hz).choose_spec

#print axioms build_ready
end Scales.Double.Transfer
