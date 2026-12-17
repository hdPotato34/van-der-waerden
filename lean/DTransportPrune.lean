import DTransportLayer
import Mathlib.Data.Finset.Powerset

/-!
Prune the ambient chain once, for all starting classes. The invariant tracks
flux out of the entire discarded set, including the initial complement.
-/

noncomputable section
namespace Scales.Double.Transport.Walk
open Finset
open scoped Classical

variable {X : Type} [Fintype X] {K : X → X → ℝ} {n : ℝ}

def Expands (K : X → X → ℝ) (n : ℝ) : Prop :=
  ∀ A : Finset X, (A.card : ℝ)*(univ \ A).card ≤
    n*(Fintype.card X)*flow K A (univ \ A)

theorem Stochastic.flow_mono (h : Stochastic K) {A B C : Finset X} (hb : B ⊆ C) :
    flow K A B ≤ flow K A C :=
  sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg hb (fun y _ _ => h.nn x y)

theorem Stochastic.flow_le (h : Stochastic K) (A B : Finset X) : flow K A B ≤ A.card := by
  apply (h.flow_mono (subset_univ B)).trans
  simp [flow,h.row]

private theorem size (Y : Finset X) :
    ((univ \ Y).card : ℝ)+Y.card = Fintype.card X := by
  exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ Y)).trans card_univ

private theorem trim [Nonempty X] (hex : Expands K n) (Y : Finset X) {D : ℝ}
    (hsize : 4*((univ \ Y).card : ℝ) ≤ 3*Fintype.card X)
    (hflux : 8*n*flow K (univ \ Y) Y ≤ D+(univ \ Y).card) :
    ((univ \ Y).card : ℝ) ≤ D := by
  have he := hex (univ \ Y)
  rw [sdiff_sdiff_self_left,univ_inter] at he
  have hpos : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  have hy : (Fintype.card X:ℝ) ≤ 4*Y.card := by linarith [size Y]
  apply le_of_mul_le_mul_left _ hpos
  linarith [mul_le_mul_of_nonneg_left hflux hpos.le,
    mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) (univ \ Y).card)]

/-- If the initial omitted fraction is at most 1/(100n), the final omitted
fraction is at most 8n times the initial one. -/
theorem prune [Nonempty X] (h : Stochastic K) (hex : Expands K n)
    (hn : 1 ≤ n) (E : Finset X)
    (he : 100*n*(univ \ E).card ≤ (Fintype.card X:ℝ)) :
    ∃ Y ⊆ E, Y.Nonempty ∧ ((univ \ Y).card : ℝ) ≤ 8*n*(univ \ E).card ∧
      Conducts K Y (1/(8*n)) := by
  let D := 8*n*(univ \ E).card
  have hn' : 0 < 8*n := by linarith
  have hD : 2*D < (Fintype.card X:ℝ) := by
    have hp : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
    unfold D
    linarith
  let safe := E.powerset.filter fun Y =>
    4*((univ \ Y).card : ℝ) ≤ 3*Fintype.card X ∧
    8*n*flow K (univ \ Y) Y ≤ D+(univ \ Y).card
  have hsafe : safe.Nonempty := by
    refine ⟨E,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,?_,?_⟩⟩
    · unfold D at hD
      nlinarith [Nat.cast_nonneg (α:=ℝ) (univ \ E).card]
    · exact (mul_le_mul_of_nonneg_left (h.flow_le _ _) hn'.le).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
  obtain ⟨Y,hY,hmin⟩ := exists_min_image safe Finset.card hsafe
  obtain ⟨hy,hsize,hflux⟩ := mem_filter.mp hY
  have ht := trim hex Y hsize hflux
  refine ⟨Y,mem_powerset.mp hy,card_pos.mp ?_,ht,?_⟩
  · have : 0 < (Y.card:ℝ) := by linarith [size Y]
    exact_mod_cast this
  intro A hA ha
  by_contra! hf
  rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hn', mul_comm] at hf
  have hnew : Y \ A ∈ safe := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp hy)),?_⟩
    have hd : Disjoint (univ \ Y) A := disjoint_sdiff_self_left.mono_right hA
    rw [sdiff_sdiff_eq_sdiff_union (subset_univ A), card_union_of_disjoint hd, Nat.cast_add]
    constructor
    · have ha' : 2*(A.card:ℝ) ≤ Y.card := by exact_mod_cast ha
      linarith [size Y]
    · rw [flow,sum_union hd]
      have hmono : flow K (univ \ Y) (Y \ A) ≤ flow K (univ \ Y) Y :=
        h.flow_mono sdiff_subset
      unfold flow at hflux hf hmono
      linarith [mul_le_mul_of_nonneg_left hmono hn'.le]
  have hmin' := hmin _ hnew
  have hcard := card_sdiff_add_card_eq_card hA
  have hem : A = ∅ := card_eq_zero.mp (by omega)
  simp [hem,flow] at hf

#print axioms prune

end Scales.Double.Transport.Walk
