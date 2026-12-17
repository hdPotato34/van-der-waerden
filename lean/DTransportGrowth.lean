import DTransportKernel

/-!
One-way reachability instead of a conditional mixing estimate. The new
reachable set retains all old points. Its size at most doubles, and the
mean increase equals the outward flux. Thus the missing-to-reached ratio
contracts at every proposal, even from very small starting classes.
-/

noncomputable section
namespace Scales.Double.Transport.Walk
open Finset
open scoped Classical

variable {X D : Type} {Y A : Finset X}

def advance (Y A : Finset X) (d : Equiv.Perm X) : Finset X :=
  A ∪ (A.filter fun x => d x ∈ Y \ A).image d

theorem mem_advance {d : Equiv.Perm X} {y : X} :
    y ∈ advance Y A d ↔ y ∈ A ∨ (y ∈ Y ∧ ∃ x ∈ A, d x = y) := by
  simp only [advance, mem_union,mem_image,mem_filter,mem_sdiff]
  constructor
  · rintro (hy|⟨x,⟨hx,hy,_⟩,rfl⟩)
    · exact Or.inl hy
    · exact Or.inr ⟨hy,x,hx,rfl⟩
  · rintro (hy|⟨hy,x,hx,rfl⟩)
    · exact Or.inl hy
    by_cases hh : d x ∈ A
    · exact Or.inl hh
    · exact Or.inr ⟨x,⟨hx,hy,hh⟩,rfl⟩

theorem advance_sub (d : Equiv.Perm X) (h : A ⊆ Y) : advance Y A d ⊆ Y := by
  intro y hy
  exact (mem_advance.mp hy).elim (fun ha => h ha) And.left

theorem sub_advance (d : Equiv.Perm X) : A ⊆ advance Y A d :=
  fun _ ha => mem_advance.mpr (Or.inl ha)

theorem card_advance (Y A : Finset X) (d : Equiv.Perm X) :
    (advance Y A d).card = A.card + (A.filter fun x => d x ∈ Y \ A).card := by
  rw [advance, card_union_of_disjoint, card_image_of_injective _ d.injective]
  apply disjoint_left.mpr
  intro y hy h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact (mem_sdiff.mp (mem_filter.mp hx).2).2 hy

def score (Y A : Finset X) : ℝ := (Y.card:ℝ)/A.card - 1

private theorem pointwise (h : A.Nonempty) (Y : Finset X) (d : Equiv.Perm X) :
    (Y.card:ℝ) * (∑ x ∈ A, if d x ∈ Y \ A then (1:ℝ) else 0) ≤
      2*(A.card:ℝ)^2 * (score Y A - score Y (advance Y A d)) := by
  let r := (A.filter fun x => d x ∈ Y \ A).card
  have hr : r ≤ A.card := card_le_card (filter_subset _ _)
  have hr' : (r:ℝ) ≤ A.card := by exact_mod_cast hr
  have ha : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr h
  rw [score,score,card_advance,Nat.cast_add, sum_boole]
  change (Y.card:ℝ)*r ≤ 2*(A.card:ℝ)^2 * (_ - ((Y.card:ℝ)/(A.card+r)-1))
  field_simp
  linarith [mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ (Y.card:ℝ)*r)]

theorem score_nn (ha : A.Nonempty) (hs : A ⊆ Y) : 0 ≤ score Y A := by
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  rw [score,sub_nonneg,le_div_iff₀ hp,one_mul]
  exact_mod_cast card_le_card hs

theorem misses (ha : A.Nonempty) (hs : A ⊆ Y) :
    ((Y \ A).card:ℝ) ≤ Y.card * score Y A := by
  have he : ((Y \ A).card:ℝ)+A.card = Y.card := by exact_mod_cast card_sdiff_add_card_eq_card hs
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have hc : (A.card:ℝ) ≤ Y.card := by exact_mod_cast card_le_card hs
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (score_nn ha hs))
  rw [score,mul_sub,mul_div_cancel₀ _ hp.ne',mul_one]
  linarith

variable [Fintype X] {K : X → X → ℝ} {φ : ℝ}

theorem conductance_flux (h : Stochastic K) (hc : Conducts K Y φ) (hφ : 0 ≤ φ) (hs : A ⊆ Y) :
    φ * A.card * (Y \ A).card ≤ Y.card * flow K A (Y \ A) := by
  by_cases hsmall : 2*A.card ≤ Y.card
  · rw [mul_comm]
    exact mul_le_mul (by exact_mod_cast card_le_card (sdiff_subset : Y \ A ⊆ Y))
      (hc A hs hsmall) (by positivity) (by positivity)
  · have hh : 2*(Y \ A).card ≤ Y.card := by
      have := card_sdiff_add_card_eq_card hs
      omega
    have he := hc _ sdiff_subset hh
    rw [sdiff_sdiff_self_left,inter_eq_right.mpr hs] at he
    have hf : flow K (Y \ A) A = flow K A (Y \ A) := by
      unfold flow
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => h.symm y x
    rw [hf] at he
    rw [mul_right_comm,mul_comm]
    exact mul_le_mul (by exact_mod_cast card_le_card hs) he (by positivity) (by positivity)

variable [Fintype D] [Nonempty D] {d : D → Equiv.Perm X}

/-- The average one-step contraction, in unnormalized sum form. -/
theorem contraction (h : Stochastic (kernel d)) (hc : Conducts (kernel d) Y φ)
    (hφ : 0 ≤ φ) (ha : A.Nonempty) (hs : A ⊆ Y) :
    (∑ i, score Y (advance Y A (d i))) ≤
      Fintype.card D * ((1-φ/2)*score Y A) := by
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have ht := sum_le_sum (s := univ) fun i _ => pointwise ha Y (d i)
  rw [← mul_sum, ← kernel_flow, ← mul_sum, sum_sub_distrib, sum_const,card_univ,nsmul_eq_mul] at ht
  have hf := mul_le_mul_of_nonneg_left (conductance_flux h hc hφ hs) (pos_card D).le
  have he : ((Y \ A).card:ℝ) = A.card * score Y A := by
    rw [score,mul_sub,mul_div_cancel₀ _ hp.ne',mul_one,eq_sub_iff_add_eq]
    exact_mod_cast card_sdiff_add_card_eq_card hs
  rw [he] at hf
  apply le_of_mul_le_mul_left _ (show 0 < 2*(A.card:ℝ)^2 by positivity)
  linarith

#print axioms contraction

end Scales.Double.Transport.Walk
