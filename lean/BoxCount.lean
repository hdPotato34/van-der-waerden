import Boxes
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Point counts under refinement and under changes of a single coordinate. -/

noncomputable section
namespace Scales.Upper.Boxes
open Finset
open scoped Classical

variable {α : Type} {p : ℕ} [NeZero p]

namespace Box
variable (B : Box α p)

def axis (i : α) : Finset (ZMod p) :=
  (range (B.m i)).image (fun j => ((B.r i + B.v*j : ℕ) : ZMod p))

omit [NeZero p] in
@[simp] theorem mem_axis (i : α) (u : ZMod p) : u ∈ B.axis i ↔
    ∃ j < B.m i, u = ((B.r i + B.v*j : ℕ) : ZMod p) := by
  simp [axis, eq_comm]

@[simp] theorem card_axis (i : α) : (B.axis i).card = B.m i := by
  unfold axis
  rw [card_image_of_injOn, card_range]
  exact fun _ hx _ hy he => B.injective_coord i (mem_range.mp hx) (mem_range.mp hy) he

variable [Fintype α]

def points : Finset (α → ZMod p) := univ.filter (· ∈ B.carrier)

@[simp] theorem mem_points {z : α → ZMod p} : z ∈ B.points ↔ z ∈ B.carrier := by
  simp [points]

theorem points_nonempty : B.points.Nonempty :=
  ⟨B.point (fun _ => 0),B.mem_points.mpr (B.point_mem B.hm)⟩

theorem card_points : B.points.card = ∏ i, B.m i := by
  have he : B.points = Fintype.piFinset B.axis := by
    ext z
    simp only [mem_points, Fintype.mem_piFinset, mem_axis]
    rfl
  rw [he, Fintype.card_piFinset]
  simp

variable [DecidableEq α]

theorem update_mem (i : α) {z : α → ZMod p} (hz : z ∈ B.points)
    {u : ZMod p} (hu : u ∈ B.axis i) : Function.update z i u ∈ B.points := by
  apply B.mem_points.mpr
  intro j
  by_cases he : j = i
  · subst j
    rw [Function.update_self]
    exact (B.mem_axis _ _).mp hu
  · rw [Function.update_of_ne he]
    exact B.mem_points.mp hz j

/-- Summing over a fresh value of coordinate i duplicates each point
exactly m i times. Other coordinates need not be ordered. -/
theorem sum_update {G : Type} [AddCommMonoid G] (i : α) (f : (α → ZMod p) → G) :
    (∑ z ∈ B.points, ∑ u ∈ B.axis i, f (Function.update z i u)) =
      B.m i • ∑ z ∈ B.points, f z := by
  let S := B.points ×ˢ B.axis i
  let swap := fun y : (α → ZMod p) × ZMod p => (Function.update y.1 i y.2, y.1 i)
  have hs : ∀ y ∈ S, swap y ∈ S := by
    intro y hy
    obtain ⟨hz,hu⟩ := mem_product.mp hy
    exact mem_product.mpr ⟨B.update_mem i hz hu,(B.mem_axis _ _).mpr (B.mem_points.mp hz i)⟩
  have hi : ∀ y ∈ S, swap (swap y) = y := by
    rintro ⟨z,u⟩ _
    simp [swap]
  calc
    _ = ∑ y ∈ S, f (swap y).1 := by unfold S; rw [sum_product]
    _ = ∑ y ∈ S, f y.1 := sum_nbij' swap swap hs hs hi hi (fun _ _ => rfl)
    _ = _ := by unfold S; rw [sum_product, sum_comm]; simp only [sum_const, card_axis]

end Box

namespace Partition
variable [Fintype α] {B : Box α p} (P : Partition B)

theorem sum_children {G : Type} [AddCommMonoid G] (f : (α → ZMod p) → G) :
    (∑ i, ∑ z ∈ (P.child i).points, f z) = ∑ z ∈ B.points, f z := by
  have hs (i : P.I) : (P.child i).points = B.points.filter (· ∈ (P.child i).carrier) := by
    ext z
    simp only [mem_filter, Box.mem_points]
    exact ⟨fun h => ⟨(P.sub i).subset h,h⟩, And.right⟩
  simp_rw [hs, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  obtain ⟨i,hi,hu⟩ := P.cover _ (B.mem_points.mp hz)
  rw [sum_eq_single i, ite_eq_left hi]
  · intro j _ hj
    exact ite_eq_right fun h => hj (hu _ h)
  · simp

theorem card_sum : ∑ i, (P.child i).points.card = B.points.card := by
  simpa using P.sum_children (fun _ => (1:ℕ))

theorem weighted {ε : ℝ} (f : P.I → ℝ)
    (h : ∀ i, f i ≤ ε * (P.child i).points.card) :
    ∑ i, f i ≤ ε * B.points.card := by
  apply (sum_le_sum (s := univ) (fun i _ => h i)).trans
  rw [← mul_sum, ← Nat.cast_sum, P.card_sum]

theorem bad_union {ε : ℝ} (bad : P.I → Finset (α → ZMod p))
    (h : ∀ i, ((bad i).card : ℝ) ≤ ε * (P.child i).points.card) :
    ((univ.biUnion bad).card : ℝ) ≤ ε * B.points.card := by
  apply le_trans _ (P.weighted (fun i => ((bad i).card : ℝ)) h)
  exact_mod_cast card_biUnion_le

theorem bad_fraction {ε : ℝ} (bad : (α → ZMod p) → Prop) [DecidablePred bad]
    (h : ∀ i, (((P.child i).points.filter bad).card : ℝ) ≤ ε * (P.child i).points.card) :
    ((B.points.filter bad).card : ℝ) ≤ ε * B.points.card := by
  have he := P.sum_children (fun z => if bad z then (1:ℝ) else 0)
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at he
  rw [← he]
  exact P.weighted _ h

end Partition

#print axioms Box.sum_update
#print axioms Box.card_points
#print axioms Partition.sum_children
#print axioms Partition.bad_union
#print axioms Partition.bad_fraction

end Scales.Upper.Boxes
