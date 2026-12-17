import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Layer counting for the conductance argument in packet-transport §5.
All edge weights and sums are unnormalized, with a symmetric stochastic
kernel on the ambient space. Edges outside the core Y are simply dropped.
-/

noncomputable section
namespace Scales.Double.Transport.Walk
open Finset
open scoped Classical

variable {X : Type}

structure Stochastic [Fintype X] (K : X → X → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ K x y
  symm : ∀ x y, K x y = K y x
  row : ∀ x, ∑ y, K x y = 1

def flow (K : X → X → ℝ) (A B : Finset X) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, K x y

def Conducts (K : X → X → ℝ) (Y : Finset X) (φ : ℝ) : Prop :=
  ∀ A ⊆ Y, 2*A.card ≤ Y.card → φ*A.card ≤ flow K A (Y \ A)

def edges (K : X → X → ℝ) (Y : Finset X) (f : X → X → ℝ) : ℝ :=
  ∑ x ∈ Y, ∑ y ∈ Y, K x y * f x y

def energy (K : X → X → ℝ) (Y : Finset X) (f : X → ℝ) : ℝ :=
  edges K Y fun x y => (f x - f y)^2

variable {K : X → X → ℝ} {Y A : Finset X} {φ : ℝ}

theorem edges_add (f g : X → X → ℝ) :
    edges K Y (fun x y => f x y + g x y) = edges K Y f + edges K Y g := by
  simp only [edges, mul_add, sum_add_distrib]

theorem edges_mul (c : ℝ) (f : X → X → ℝ) :
    edges K Y (fun x y => c * f x y) = c * edges K Y f := by
  simp only [edges, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def cut (A : Finset X) (x y : X) : ℝ := if x ∈ A then if y ∈ A then 0 else 1 else 0

theorem edges_cut (hA : A ⊆ Y) : edges K Y (cut A) = flow K A (Y \ A) := by
  unfold edges flow cut
  simp only [mul_ite, mul_zero, mul_one, ← ite_sum_zero, ← sum_filter,
    filter_mem_eq_inter, inter_eq_right.mpr hA]
  simp [sdiff_eq_filter, sum_filter]

variable [Fintype X]

theorem Stochastic.mono (h : Stochastic K) {f g : X → X → ℝ}
    (hle : ∀ x ∈ Y, ∀ y ∈ Y, f x y ≤ g x y) : edges K Y f ≤ edges K Y g :=
  sum_le_sum fun x hx => sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_left (hle x hx y hy) (h.nn x y)

theorem Stochastic.flip (h : Stochastic K) (Y : Finset X) (f : X → X → ℝ) :
    edges K Y (fun x y => f y x) = edges K Y f := by
  unfold edges
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [h.symm y x]

private theorem layer (h : Stochastic K) (hc : Conducts K Y φ)
    (g : X → ℝ) (hg : ∀ x ∈ Y, 0 ≤ g x)
    (hs : 2*(Y.filter (fun x => 0 < g x)).card ≤ Y.card) :
    φ * (∑ x ∈ Y, g x) ≤ edges K Y (fun x y => max (g x - g y) 0) := by
  let A := Y.filter (fun x => 0 < g x)
  have ha : A ⊆ Y := filter_subset _ _
  by_cases hn : A.Nonempty
  · obtain ⟨u,hu,hm⟩ := exists_min_image A g hn
    have hp : 0 < g u := (mem_filter.mp hu).2
    let f := fun x => max (g x - g u) 0
    have hs' : Y.filter (fun x => 0 < f x) ⊂ A := by
      refine ⟨fun x hx => ?_,fun ht => ?_⟩
      · obtain ⟨hy,hx⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hy,by simpa [f] using (hp.trans
          (sub_pos.mp (by simpa [f] using hx : 0 < g x - g u)))⟩
      · simpa [f] using (mem_filter.mp (ht hu)).2
    have ih := layer h hc f (fun _ _ => le_max_right _ _)
      ((Nat.mul_le_mul_left 2 (card_le_card hs'.1)).trans hs)
    have he : (∑ x ∈ Y, g x) = (∑ x ∈ Y, f x) + g u * A.card := by
      have hw : g u * A.card = ∑ x ∈ Y, if x ∈ A then g u else 0 := by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr ha]
        simp [mul_comm]
      rw [hw, ← sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      by_cases ax : x ∈ A
      · rw [ite_eq_left ax, show f x = g x - g u from max_eq_left (sub_nonneg.mpr (hm x ax))]
        ring
      · have hx0 := (hg x hx).antisymm (le_of_not_gt (fun hp => ax (mem_filter.mpr ⟨hx,hp⟩)))
        simp [ax, f, ← hx0, hp.le]
    rw [he, mul_add, mul_left_comm φ (g u)]
    refine le_trans (add_le_add ih (mul_le_mul_of_nonneg_left (hc A ha hs) hp.le)) ?_
    rw [← edges_cut ha, ← edges_mul, ← edges_add]
    apply h.mono
    intro x hx y hy
    have outside (z) (hz : z ∈ Y) (hnz : z ∉ A) : g z = 0 :=
      (le_of_not_gt fun hp => hnz (mem_filter.mpr ⟨hz,hp⟩)).antisymm (hg z hz)
    by_cases ax : x ∈ A
    · by_cases ay : y ∈ A
      · simp [cut, ax, ay, f, max_eq_left (sub_nonneg.mpr (hm x ax)),
          max_eq_left (sub_nonneg.mpr (hm y ay)), sub_sub_sub_cancel_right]
      · simp [cut, ax, ay, f, outside y hy ay, max_eq_left (sub_nonneg.mpr (hm x ax)),
          hp.le, (hg x hx), sub_add_cancel]
    · simp [cut, ax, f, outside x hx ax, hp.le, hg y hy]
  · have he : ∀ x ∈ Y, g x = 0 := fun x hx =>
      (le_of_not_gt fun hp => hn ⟨x, mem_filter.mpr ⟨hx,hp⟩⟩).antisymm (hg x hx)
    rw [sum_eq_zero he, mul_zero]
    exact sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (h.nn _ _) (le_max_right _ _)
termination_by (Y.filter (fun x => 0 < g x)).card
decreasing_by exact card_lt_card hs'

theorem coarea (h : Stochastic K) (hc : Conducts K Y φ)
    (g : X → ℝ) (hg : ∀ x ∈ Y, 0 ≤ g x)
    (hs : 2*(Y.filter (fun x => 0 < g x)).card ≤ Y.card) :
    2 * φ * (∑ x ∈ Y, g x) ≤ edges K Y (fun x y => |g x - g y|) := by
  have hl := layer h hc g hg hs
  rw [mul_assoc, two_mul]
  refine (add_le_add hl hl).trans ?_
  conv_lhs => rhs; rw [← h.flip]
  rw [← edges_add]
  apply h.mono
  intro x _ y _
  rcases le_total (g x) (g y) with ha | ha
  · rw [max_eq_right (sub_nonpos.mpr ha), max_eq_left (sub_nonneg.mpr ha),
      abs_of_nonpos (sub_nonpos.mpr ha)]
    linarith
  · rw [max_eq_left (sub_nonneg.mpr ha), max_eq_right (sub_nonpos.mpr ha),
      abs_of_nonneg (sub_nonneg.mpr ha)]
    linarith

end Scales.Double.Transport.Walk
