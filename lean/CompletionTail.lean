import Completion
import Tail

/-! Combine the signed completion estimates with truncation. A partition
is supplied by its cell labels. Admissibility P may require that a cell
intersected with the interval be an ordinary progression. Length on the
interval is measured by the sum of its indicator I over that cell. -/

namespace Scales.Upper.Completion
open Finset
noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G] {k m : ℕ}

theorem contradiction (hk : 0 < k) (A I : G → ℝ) (δ l ξ τ : ℝ)
    (hA : unitBound A) (hI : unitBound I) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hl : 1 ≤ l) (hl2 : l ≤ 2) (hl3 : l^(k-1) ≤ 3)
    (hx : 0 ≤ ξ) (ht : 0 < τ) (htx : 128*k*ξ ≤ τ)
    (hsmall : 4 * δ^(k-1) * ((l-1)*δ) ≤ τ/64)
    (hmean : avg A = δ * avg I)
    (hgap : k * τ ≤ count (k := k) (fun _ t => δ * I t) - count (k := k) (fun _ => A))
    (ha : Approx k A I (l*δ) ξ) : False := by
  let U := 4 * δ^(k-1)
  obtain ⟨T, V, _, _, hstart, herr, hu, hr⟩ :=
    tail_inputs hk A I δ l ξ τ U hA hI hd hd1 hl hl2 hl3 hx rfl hsmall hgap ha
  let D : G → ℝ := fun t => if U < T t then 1 else 0
  have hD : unitBound D := by intro t; unfold D; split <;> simp
  have hzero : avg (fun t => δ * I t - A t) = 0 := by
    unfold avg at hmean ⊢
    simp only [mul_sub, sum_sub_distrib, hmean, mul_sum, mul_left_comm δ (mass G), sub_self]
  have hz (t : G) : |δ * I t - A t| ≤ 1 := by
    have h0 := mul_nonneg hd (hI t).1
    have h1 := (mul_le_of_le_one_right hd (hI t).2).trans hd1
    exact abs_le.mpr ⟨by linarith [(hA t).2], by linarith [(hA t).1]⟩
  have hU : U ≤ 4 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd hd1)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine Tail.contradiction (fun _ => mass G) (fun t => δ * I t - A t)
    T V D k ξ τ U hk1 hx ht htx (by unfold U; positivity) hU
    (fun _ => by unfold mass; positivity) hz hzero (fun t => (hD t).1)
    ?_ ?_ hstart herr (hr D hD) hu
  · intro t ht'
    by_cases h : U < T t
    · exact h.le
    simp [D, h] at ht'
  · intro t _ h
    simp [D, h]

def cell (f : G → Fin m) (a : Fin m) := univ.filter fun t => f t = a

/-- Each completion can have its own number of cells, label map and
real step values. No bound on those values is required. -/
def Partitions (k : ℕ) (P : Finset G → Prop) (L ξ : ℝ) :=
  ∀ (i : Fin k) (g : Fin k → G → ℝ), (∀ j, unitBound (g j)) →
    ∃ (m : ℕ) (f : G → Fin m) (v : Fin m → ℝ),
      (∀ a, P (cell f a)) ∧ mass G * m * L ≤ ξ ∧
      avg (fun t => |complete i g t - v (f t)|) ≤ ξ

/-- An increment on a cell with at least L points of the interval.
A and I can also be fractional indicators. -/
def Increment (P : Finset G → Prop) (A I : G → ℝ) (L c : ℝ) :=
  ∃ S : Finset G, P S ∧ L ≤ (∑ t ∈ S, I t) ∧ c * (∑ t ∈ S, I t) < ∑ t ∈ S, A t

private def clip (x : ℝ) := max 0 (min x 1)

private theorem clip_error (T x : ℝ) (ht : 0 ≤ T ∧ T ≤ 1) :
    |T - clip x| ≤ |T - x| := by
  rcases le_or_gt x 0 with h|h
  · rw [clip, max_eq_left ((min_le_left _ _).trans h), sub_zero, abs_of_nonneg ht.1]
    linarith only [h, le_abs_self (T - x)]
  rcases le_or_gt x 1 with h'|h'
  · rw [clip, min_eq_left h', max_eq_right h.le]
  rw [clip, min_eq_right h'.le, max_eq_right zero_le_one, abs_of_nonpos (sub_nonpos.mpr ht.2)]
  linarith only [h', neg_le_abs (T - x)]

omit [AddCommGroup G] in
private theorem partition_upper {P : Finset G → Prop} {A I : G → ℝ} {L c ξ U : ℝ}
    (f : G → Fin m) (w : Fin m → ℝ) (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hAI : ∀ t, A t ≤ I t) (hI : unitBound I) (hf : ∀ a, P (cell f a))
    (hm : mass G * m * L ≤ ξ) (hno : ¬ Increment P A I L c)
    (hw : ∀ t, 0 ≤ w (f t) ∧ w (f t) ≤ U) (hU : 0 ≤ U) :
    avg (fun t => (A t - c * I t) * w (f t)) ≤ U * ξ := by
  have hp : 0 ≤ mass G := by unfold mass; positivity
  have hcell (a : Fin m) :
      (∑ t ∈ cell f a, mass G * ((A t - c * I t) * w (f t))) ≤ mass G * (L * U) := by
    rcases (cell f a).eq_empty_or_nonempty with he|⟨x, hx⟩
    · rw [he, sum_empty]
      positivity
    have hw' := hw x
    rw [(mem_filter.mp hx).2] at hw'
    have hd : (∑ t ∈ cell f a, A t) - c * (∑ t ∈ cell f a, I t) ≤ L := by
      rcases le_or_gt L (∑ t ∈ cell f a, I t) with h|h
      · apply le_trans _ hL
        exact sub_nonpos.mpr (le_of_not_gt fun hh => hno ⟨_, hf a, h, hh⟩)
      have hs := sum_le_sum (s := cell f a) (fun t _ => hAI t)
      exact (sub_le_self _ (mul_nonneg hc (sum_nonneg fun t _ => (hI t).1))).trans
        (hs.trans h.le)
    apply le_trans _ (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hd hw'.1).trans
        (mul_le_mul_of_nonneg_left hw'.2 hL)) hp)
    rw [mul_sum, ← sum_sub_distrib, sum_mul, mul_sum]
    exact le_of_eq (sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2])
  unfold avg
  rw [← sum_fiberwise univ f]
  apply (sum_le_sum (s := univ) (fun a _ => hcell a)).trans
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hm hU]

/-- Each cell shorter than L costs at most L * U before normalization.
On every longer cell the absence of an increment makes the sum nonpositive. -/
theorem approx_of_partitions (P : Finset G → Prop) (A I : G → ℝ) (L c ξ : ℝ)
    (hL : 0 ≤ L) (hc : 0 ≤ c) (hI : unitBound I) (hAI : ∀ t, A t ≤ I t)
    (hp : Partitions k P L ξ) (hno : ¬ Increment P A I L c) : Approx k A I c ξ := by
  intro i g hg
  obtain ⟨m, f, v, hf, hm, he⟩ := hp i g hg
  refine ⟨fun t => clip (v (f t)), ?_, ?_, ?_⟩
  · intro t
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  · apply le_trans _ he
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (clip_error _ _ (complete_unit i g (fun j _ => hg j) t)) (by unfold mass; positivity)
  · intro U w hw
    exact partition_upper f (fun a => w (clip (v a))) hL hc hAI hI hf hm hno hw
      ((hw 0).1.trans (hw 0).2)

/-- Conditional relative density increment for an admissible cell,
from the count gap and the partition approximation theorem. -/
theorem increment (hk : 0 < k) (P : Finset G → Prop) (A I : G → ℝ) (L δ l ξ τ : ℝ)
    (hA : unitBound A) (hI : unitBound I) (hAI : ∀ t, A t ≤ I t)
    (hL : 0 ≤ L) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hl : 1 ≤ l) (hl2 : l ≤ 2) (hl3 : l^(k-1) ≤ 3)
    (hx : 0 ≤ ξ) (ht : 0 < τ) (htx : 128*k*ξ ≤ τ)
    (hsmall : 4 * δ^(k-1) * ((l-1)*δ) ≤ τ/64)
    (hmean : avg A = δ * avg I)
    (hgap : k * τ ≤ count (k := k) (fun _ t => δ * I t) - count (k := k) (fun _ => A))
    (hp : Partitions k P L ξ) : Increment P A I L (l*δ) := by
  by_contra hno
  have hc := mul_nonneg (zero_le_one.trans hl) hd
  exact contradiction hk A I δ l ξ τ hA hI hd hd1 hl hl2 hl3 hx ht htx hsmall hmean hgap
    (approx_of_partitions P A I L (l*δ) ξ hL hc hI hAI hp hno)

#print axioms contradiction
#print axioms approx_of_partitions
#print axioms increment

end
end Scales.Upper.Completion
