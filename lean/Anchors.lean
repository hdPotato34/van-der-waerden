import BoxCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Choose anchors by minimizing the number of missing hits plus a
linear price per anchor. This avoids a random sample without replacement. -/
noncomputable section
namespace Scales.Upper.Boxes
open Finset

section Rows
variable {I U : Type} [DecidableEq U] (P : I → U → Prop) [∀ i, DecidablePred (P i)]

private def need (A : Finset U) (i : I) : ℝ := ((2 - (A.filter (P i)).card : ℕ) : ℝ)

private theorem saved (A : Finset U) (i : I) (u : U) :
    (if P i u ∧ (A.filter (P i)).card < 2 then (1:ℝ) else 0) ≤
      need P A i - need P (insert u A) i +
        (if P i u ∧ (A.filter (P i)).card < 2 ∧ u ∈ A then 1 else 0) := by
  by_cases ha : u ∈ A
  · simp [ha, insert_eq_of_mem ha]
  have hn : u ∉ A.filter (P i) := fun hu => ha (mem_filter.mp hu).1
  by_cases hp : P i u
  · simp only [hp, true_and, ha, and_false, ite_false, add_zero, need, filter_insert,
      ite_true, card_insert_of_notMem hn]
    split
    next h =>
      rw [le_sub_iff_add_le]
      exact_mod_cast (show 1 + (2 - ((A.filter (P i)).card + 1)) ≤
        2 - (A.filter (P i)).card by omega)
    next h =>
      rw [le_sub_iff_add_le, zero_add]
      exact Nat.cast_le.mpr (by omega)
  · simp [hp, need, filter_insert]

private theorem row_cost (A L : Finset U) (i : I) :
    (∑ u ∈ L, if P i u ∧ (A.filter (P i)).card < 2 then (1:ℝ) else 0) ≤
      (∑ u ∈ L, (need P A i - need P (insert u A) i)) + 1 := by
  apply (sum_le_sum (s := L) (fun u _ => saved P A i u)).trans
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  by_cases h : (A.filter (P i)).card < 2
  · simp only [h, true_and, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hsub : L.filter (fun u => P i u ∧ u ∈ A) ⊆ A.filter (P i) := by
      intro u hu
      exact mem_filter.mpr (mem_filter.mp hu).2.symm
    exact_mod_cast (card_le_card hsub).trans (show (A.filter (P i)).card ≤ 1 by omega)
  · simp [h]

/-- Rows are counted with multiplicity. A deficient row is charged once
for every hit in that row, including its possible single chosen hit. -/
theorem anchor_rows (T : Finset I) (L : Finset U) (ht : T.Nonempty)
    {ε : ℝ} (he : 0 < ε) (hm : 2 ≤ ε * L.card) :
    ∃ A : Finset U, A ⊆ L ∧ (A.card:ℝ) ≤ 4/ε ∧
      (∑ i ∈ T, ∑ u ∈ L, if P i u ∧ (A.filter (P i)).card < 2 then (1:ℝ) else 0) ≤
        L.card * (ε * T.card) := by
  have ht' : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr ht
  let c := ε * T.card / 2
  have hc : 0 < c := by unfold c; positivity
  let potential := fun A : Finset U => (∑ i ∈ T, need P A i) + A.card * c
  obtain ⟨A,ha,ha'⟩ := L.powerset.exists_min_image potential ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have haL := mem_powerset.mp ha
  refine ⟨A,haL,?_,?_⟩
  · have h := ha' ∅ (mem_powerset.mpr (empty_subset _))
    have h0 : 0 ≤ ∑ i ∈ T, need P A i := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 : A.card*c ≤ potential ∅ := (le_add_of_nonneg_left h0).trans h
    apply le_of_mul_le_mul_right _ hc
    apply h1.trans
    simp [potential, need, c]
    field_simp
    linarith
  have gain (u : U) (hu : u ∈ L) :
      ∑ i ∈ T, (need P A i - need P (insert u A) i) ≤ c := by
    by_cases hu' : u ∈ A
    · simpa [insert_eq_of_mem hu'] using hc.le
    have h := ha' (insert u A) (mem_powerset.mpr (insert_subset hu haL))
    unfold potential at h
    rw [card_insert_of_notMem hu', Nat.cast_add, Nat.cast_one] at h
    rw [sum_sub_distrib]
    linarith
  apply (sum_le_sum (s := T) (fun i _ => row_cost P A L i)).trans
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_comm]
  apply (add_le_add_left (sum_le_sum gain) _).trans
  rw [sum_const, nsmul_eq_mul]
  unfold c
  linarith only [mul_le_mul_of_nonneg_right hm ht'.le]

end Rows

namespace Box

/-- Select at most 4/ε anchor values along axis i. The points of S in
fibres containing fewer than two selected hits cost at most ε of B. -/
theorem anchors {α : Type} {p : ℕ} [Fintype α] [DecidableEq α] [NeZero p]
    (B : Box α p) (i : α) (S : Finset (α → ZMod p)) {ε : ℝ}
    (he : 0 < ε) (hm : 2 ≤ ε * B.m i) :
    ∃ A : Finset (ZMod p), A ⊆ B.axis i ∧ (A.card:ℝ) ≤ 4/ε ∧
      ((B.points.filter fun z => z ∈ S ∧
        (A.filter fun u => Function.update z i u ∈ S).card < 2).card : ℝ) ≤ ε * B.points.card := by
  let P := fun (z : α → ZMod p) u => Function.update z i u ∈ S
  obtain ⟨A,ha,hc,h⟩ := anchor_rows P B.points (B.axis i) B.points_nonempty he
    (by rw [B.card_axis]; exact hm)
  refine ⟨A,ha,hc,?_⟩
  let bad := fun z => z ∈ S ∧ (A.filter (P z)).card < 2
  have heq := B.sum_update i (fun z => if bad z then (1:ℝ) else 0)
  simp only [bad, P, Function.update_idem] at heq
  unfold P at h
  rw [heq, nsmul_eq_mul, B.card_axis, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast B.hm i)

end Box

#print axioms anchor_rows
#print axioms Box.anchors

end Scales.Upper.Boxes
