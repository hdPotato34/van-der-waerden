import DPacketRelation

/-! Recursive goodness on restrictions. Children use only the remaining axes. -/
noncomputable section
namespace Scales.Double.Delete
open Finset Function
open scoped Classical BigOperators

variable {I G : Type} [DecidableEq I] [AddCommGroup G] [DecidableEq G]
  [Fintype G] [Fintype I] {k H : ℕ}
  (D : (I → G) → Finset G) (A : Offsets I G k H) (b η : ℝ)

def Requirements (S : Finset I) (i : I) (t : I → G) (child : (I → G) → Prop) : Prop :=
  miss (fun r => Relation D A b S i t (t i) r) ≤ 1/100 ∧
  miss (fun r => Relation D A b S i t (t i+r) (-r)) ≤ 1/100 ∧
  (∀ j, child (update t i (triple (A i) j))) ∧
  miss (fun r => ∀ j, child (update t i (r + entry (A i) j))) ≤ η

def Good (S : Finset I) (t : I → G) : Prop :=
  ∀ i, i ∈ S → Requirements D A b η S i t (Good (S.erase i))
termination_by S.card
decreasing_by exact card_erase_lt_of_mem (by assumption)

theorem good_empty (t : I → G) : Good D A b η ∅ t := by rw [Good]; simp

theorem good_congr {B : Offsets I G k H} {S : Finset I} (he : ∀ j ∈ S, A j = B j)
    (t : I → G) : Good D A b η S t ↔ Good D B b η S t := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    rw [Good.eq_1 D A b η S,Good.eq_1 D B b η S]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    have hc : Good D A b η (S.erase i) = Good D B b η (S.erase i) := by
      exact funext fun u => propext (ih _ (erase_ssubset hi)
        (fun j hj => he j (mem_of_mem_erase hj)) u)
    unfold Requirements
    simp only [hc,relation_congr D A he hi,he i hi]

variable {D A b η} {S : Finset I} {t : I → G} {i : I}

theorem Good.at_axis (hg : Good D A b η S t) (hi : i ∈ S) :
    Requirements D A b η S i t (Good D A b η (S.erase i)) := by
  rw [Good] at hg
  exact hg i hi

theorem Good.fixed (hg : Good D A b η S t) (hi : i ∈ S) {x : G}
    (hx : x ∈ core (A i)) : Good D A b η (S.erase i) (update t i x) := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact (hg.at_axis hi).2.2.1 j

theorem Good.random (hg : Good D A b η S t) (hi : i ∈ S) :
    miss (fun r => ∀ x ∈ line (A i) r, Good D A b η (S.erase i) (update t i x)) ≤ η := by
  apply le_trans _ (hg.at_axis hi).2.2.2
  refine miss_mono fun r h x hx => ?_
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact h j

/-- Fix the offsets on the coordinate being removed, then use the
lower-dimensional bound at the resulting fixed argument. -/
theorem child_bound {δ : ℝ} (t : I → G) (f : Axis G k H → G)
    (h : ∀ u, miss (fun A : Offsets I G k H => Good D A b η (S.erase i) u) ≤ δ) :
    miss (fun A : Offsets I G k H =>
      Good D A b η (S.erase i) (update t i (f (A i)))) ≤ δ := by
  rw [miss_resample i]
  simp only [update_self,miss]
  rw [expect_comm]
  refine expect_le univ_nonempty fun a _ => ?_
  apply le_trans _ (h (update t i (f a)))
  apply le_of_eq
  refine miss_congr fun A => good_congr D (update A i a) b η ?_ _
  exact fun j hj => update_of_ne (mem_erase.mp hj).1 _ _

end Scales.Double.Delete
