import DEntPull
import Anchors
import Form

/-!
# Two anchors at a time

Retain points of a dense domain along with two fixed, distinct
coordinate replacements. Applying this operation recursively gives
all required interpolation vertices.
-/

noncomputable section
namespace Scales.Double.Records
open Finset Function Scales.Upper Real
open scoped Classical BigOperators

variable {p : ℕ} {I J : Type} [DecidableEq I] [DecidableEq J]
local notation "F" => ZMod p
open Scales.Upper.Boxes
variable [Fintype I] [Fact p.Prime]
variable {B : Box I p} {D : Domain I p} {δ : ℝ}

def Dense (B : Box I p) (D : Domain I p) (δ : ℝ) :=
  δ * B.points.card ≤ ((B.points.filter D).card:ℝ)

def thin (δ : ℝ) := δ^3 / 128

theorem thin_pos (h : 0 < δ) : 0 < thin δ := by unfold thin; positivity

theorem thin_le (h : 0 < δ) (h' : δ ≤ 1) : thin δ ≤ δ := by
  have he := pow_le_pow_of_le_one h.le h' (show 1 ≤ (3:ℕ) by decide)
  rw [pow_one] at he
  unfold thin
  linarith

def triple (D : Domain I p) (i : I) (u v : F) (x : I → F) :=
  D x ∧ D (update x i u) ∧ D (update x i v)

omit [DecidableEq I] in
theorem Dense.pos (h : Dense B D δ) (hd : 0 < δ) : (B.points.filter D).Nonempty :=
  card_pos.mp (Nat.cast_pos.mp ((mul_pos hd (Nat.cast_pos.mpr (card_pos.mpr
    B.points_nonempty))).trans_le h))

theorem anchors (h : Dense B D δ) (hd : 0 < δ) (i : I) (hm : 4 ≤ δ * B.m i) :
    ∃ u ∈ B.axis i, ∃ v ∈ B.axis i, u ≠ v ∧ Dense B (triple D i u v) (thin δ) := by
  let T := B.points.filter D
  obtain ⟨A,hA,ha,hbad⟩ := B.anchors i T (show 0 < δ/2 by positivity) (by linarith)
  let H (x : I → F) := A.filter fun u => update x i u ∈ T
  let U := B.points.filter fun x => x ∈ T ∧ (H x).card < 2
  let P := (A ×ˢ A).filter fun z => z.1 ≠ z.2
  let R (z : F × F) := B.points.filter (triple D i z.1 z.2)
  have hsub : T ⊆ U ∪ P.biUnion R := by
    intro x hx
    obtain ⟨hB,hx'⟩ := mem_filter.mp hx
    by_cases he : (H x).card < 2
    · exact mem_union_left _ (mem_filter.mpr ⟨hB,hx,he⟩)
    obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp (show 1 < (H x).card by omega)
    obtain ⟨hua,hut⟩ := mem_filter.mp hu
    obtain ⟨hva,hvt⟩ := mem_filter.mp hv
    have hp : (u,v) ∈ P := mem_filter.mpr ⟨mem_product.mpr ⟨hua,hva⟩,hne⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨(u,v),hp,
      mem_filter.mpr ⟨hB,hx',(mem_filter.mp hut).2,(mem_filter.mp hvt).2⟩⟩)
  have hcount : T.card ≤ U.card + ∑ z ∈ P, (R z).card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have hu : (U.card:ℝ) ≤ δ/2 * B.points.card := hbad
  have ht : δ * B.points.card ≤ (T.card:ℝ) := h
  have hp : (P.card:ℝ) ≤ (4/(δ/2))^2 := by
    have hp' : P.card ≤ A.card^2 := (card_le_card (filter_subset _ _)).trans_eq
      (by rw [card_product, sq])
    exact (show (P.card:ℝ) ≤ (A.card:ℝ)^2 by exact_mod_cast hp').trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) ha _)
  have hn : 0 < (B.points.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr B.points_nonempty)
  have hd' : 0 < δ * B.points.card := mul_pos hd hn
  have hpe : P.Nonempty := by
    by_contra! he
    rw [he, sum_empty, add_zero] at hcount
    linarith [show (T.card:ℝ) ≤ U.card by exact_mod_cast hcount]
  obtain ⟨z,hz,hmax⟩ := exists_max_image P (fun z => (R z).card) hpe
  obtain ⟨hmem,hneq⟩ := mem_filter.mp hz
  obtain ⟨hu',hv'⟩ := mem_product.mp hmem
  refine ⟨z.1,hA hu',z.2,hA hv',hneq,?_⟩
  have hbound : T.card ≤ U.card + P.card * (R z).card :=
    hcount.trans (Nat.add_le_add_left (by simpa using sum_le_sum hmax) _)
  have hbound' : (T.card:ℝ) ≤ U.card + (P.card:ℝ) * (R z).card := by exact_mod_cast hbound
  have hh : δ/2 * B.points.card ≤ (4/(δ/2))^2 * (R z).card := by
    linarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (R z).card : (0:ℝ) ≤ _)]
  change thin δ * B.points.card ≤ (R z).card
  unfold thin
  field_simp at hh
  linarith

end Scales.Double.Records
