import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real arithmetic progression averages. The one-slot bound uses an
approximant for each completion separately. In the iteration every new
input is bounded by one even if the extracted scalar exceeds one. -/
namespace Scales.Upper.Completion
open Finset
noncomputable section

variable {k : ℕ} {G : Type} [Fintype G] [AddCommGroup G]

def unitBound {X : Type} (f : X → ℝ) := ∀ t, 0 ≤ f t ∧ f t ≤ 1

def mass (G : Type) [Fintype G] : ℝ := (Fintype.card G : ℝ)⁻¹

def avg (f : G → ℝ) : ℝ := ∑ t, mass G * f t

def count (g : Fin k → G → ℝ) : ℝ :=
  avg fun y => avg fun x => ∏ j, g j (x + j.val • y)

def complete (i : Fin k) (g : Fin k → G → ℝ) (t : G) : ℝ :=
  avg fun y => ∏ j ∈ univ.erase i, g j (t - i.val • y + j.val • y)

omit [AddCommGroup G] in
private theorem mass_nonneg : 0 ≤ mass G := by unfold mass; positivity

omit [AddCommGroup G] in
private theorem avg_mono {f h : G → ℝ} (hf : ∀ t, f t ≤ h t) :
    avg f ≤ avg h :=
  sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hf t) mass_nonneg

private theorem avg_const (c : ℝ) : avg (fun _ : G => c) = c := by
  have hp : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp only [avg, mass, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hp, one_mul]

omit [AddCommGroup G] in
private theorem avg_mul (c : ℝ) (f : G → ℝ) :
    avg (fun t => c * f t) = c * avg f := by
  simp only [avg, mul_sum, mul_left_comm c]

theorem complete_unit (i : Fin k) (g : Fin k → G → ℝ)
    (hg : ∀ j, j ≠ i → unitBound (g j)) : unitBound (complete i g) := by
  intro t
  constructor
  · apply (avg_const (G := G) 0).ge.trans
    apply avg_mono
    intro y
    exact prod_nonneg fun j hj => (hg j (mem_erase.mp hj).1 _).1
  · apply le_trans _ (avg_const (G := G) 1).le
    apply avg_mono
    intro y
    exact prod_le_one₀ (fun j hj => (hg j (mem_erase.mp hj).1 _).1)
      fun j hj => (hg j (mem_erase.mp hj).1 _).2

/-- Move the origin to the distinguished slot. Its own value in h is immaterial. -/
theorem pairing (i : Fin k) (g h : Fin k → G → ℝ) (he : ∀ j, j ≠ i → g j = h j) :
    count g = avg fun t => g i t * complete i h t := by
  let F := fun y t : G => g i t * ∏ j ∈ univ.erase i,
    h j (t - i.val • y + j.val • y)
  have hr (y : G) :
      avg (fun x => ∏ j, g j (x + j.val • y)) = avg (F y) := by
    let e : G ≃ G := ⟨(· + i.val • y), (· - i.val • y),
      fun _ => add_sub_cancel_right _ _, fun _ => sub_add_cancel _ _⟩
    unfold avg
    refine Eq.trans ?_ (Equiv.sum_comp e (fun t => mass G * F y t))
    refine sum_congr rfl fun x _ => ?_
    change _ = mass G * F y (x + i.val • y)
    dsimp only [F]
    rw [add_sub_cancel_right, ← mul_prod_erase _ _ (mem_univ i)]
    congr 2
    exact prod_congr rfl fun j hj => by rw [he j (mem_erase.mp hj).1]
  unfold count
  simp_rw [hr]
  have hs : avg (fun y => avg (F y)) = avg (fun t => avg (fun y => F y t)) := by
    unfold avg
    simp only [mul_sum]
    exact sum_comm
  rw [hs]
  exact congrArg avg (funext fun t => avg_mul (g i t) _)

def mix (A B : G → ℝ) (s : Finset (Fin k)) (j : Fin k) := if j ∈ s then A else B

/-- Telescope from B = δ 1_I to A = 1_A. The sign is preserved. -/
theorem signed (hk : 0 < k) (A B : G → ℝ) (τ : ℝ)
    (hgap : k * τ ≤ count (k := k) (fun _ => B) - count (k := k) (fun _ => A)) :
    ∃ (i : Fin k) (s : Finset (Fin k)), i ∉ s ∧
      τ ≤ avg (fun t => (B t - A t) * complete i (mix A B s) t) := by
  by_contra h
  have hstep (s : Finset (Fin k)) (i : Fin k) (hi : i ∉ s) :
      count (mix A B s) - count (mix A B (insert i s)) < τ := by
    have ha : count (mix A B (insert i s)) =
        avg (fun t => A t * complete i (mix A B s) t) := by
      rw [pairing i _ (mix A B s) (fun j hj => by simp [mix, hj])]
      simp [mix]
    have hb : count (mix A B s) = avg (fun t => B t * complete i (mix A B s) t) := by
      rw [pairing i _ (mix A B s) (fun _ _ => rfl)]
      simp [mix, hi]
    have ht : avg (fun t => (B t - A t) * complete i (mix A B s) t) < τ :=
      lt_of_not_ge fun he => h ⟨i, s, hi, he⟩
    rw [hb, ha]
    simpa only [avg, sub_mul, mul_sub, sum_sub_distrib] using ht
  have hs (s : Finset (Fin k)) (hne : s.Nonempty) :
      count (k := k) (fun _ => B) - count (mix A B s) < s.card * τ := by
    induction s using Finset.induction_on with
    | empty => simp at hne
    | @insert i s hi ih =>
      have hw : count (k := k) (fun _ => B) - count (mix A B s) ≤ s.card * τ := by
        rcases s.eq_empty_or_nonempty with he|he
        · simp [he, show mix (k := k) A B ∅ = fun _ => B from by funext j; simp [mix]]
        exact (ih he).le
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      linarith only [hw, hstep s i hi]
  have hh := hs univ ⟨⟨0, hk⟩, mem_univ _⟩
  exact (not_lt_of_ge hgap) (by
    simpa [show mix (k := k) A B univ = fun _ => A from by funext j; simp [mix]] using hh)

omit [AddCommGroup G] in
/-- The unscaled replacement estimate for one slot, from a supplied
approximant V and the upper estimate on that approximant. -/
theorem one_slot (A I T V : G → ℝ) (c ξ : ℝ)
    (habs : ∀ t, |A t - c * I t| ≤ 2)
    (happrox : avg (fun t => |T t - V t|) ≤ ξ)
    (hupper : avg (fun t => (A t - c * I t) * V t) ≤ ξ) :
    avg (fun t => A t * T t) ≤ c * avg (fun t => I t * T t) + 3 * ξ := by
  have hp (t : G) : A t * T t ≤ c * (I t * T t) +
      (A t - c * I t) * V t + 2 * |T t - V t| := by
    have hl := le_abs_self ((A t - c * I t) * (T t - V t))
    rw [abs_mul] at hl
    linarith only [hl.trans (mul_le_mul_of_nonneg_right (habs t) (abs_nonneg _))]
  have hw := avg_mono hp
  have ha (f g : G → ℝ) : avg (fun t => f t + g t) = avg f + avg g := by
    simp only [avg, mul_add, sum_add_distrib]
  rw [ha, ha, avg_mul c, avg_mul 2] at hw
  linarith only [hw, happrox, hupper]

/-- The estimate applies to each choice of the other slots. -/
def SlotBound (k : ℕ) (A I : G → ℝ) (c ξ : ℝ) :=
  ∀ (j : Fin k) (g : Fin k → G → ℝ), (∀ a, unitBound (g a)) →
    avg (fun t => A t * complete j g t) ≤
      c * avg (fun t => I t * complete j g t) + 3 * ξ

/-- For a fixed arbitrary D, collapse the remaining slots by induction.
Each factor is A or δI. At every intermediate step only unit-bounded
inputs occur in the count, with λδ extracted outside the average. -/
theorem iterate (i : Fin k) (g : Fin k → G → ℝ) (D A I : G → ℝ) (δ l ξ : ℝ)
    (hD : unitBound D) (hI : unitBound I) (hg : ∀ j, unitBound (g j))
    (hmix : ∀ j, j ≠ i → g j = A ∨ g j = fun t => δ * I t)
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (hl : 1 ≤ l) (hx : 0 ≤ ξ)
    (hslot : SlotBound k A I (l*δ) ξ) :
    avg (fun t => D t * complete i g t) ≤
      (l*δ)^(k-1) * avg D + l^(k-1) * (3 * (↑(k-1 : ℕ) : ℝ) * ξ) := by
  have hl0 : 0 ≤ l := zero_le_one.trans hl
  have hc : 0 ≤ l*δ := mul_nonneg hl0 hd
  have hc1 : δ ≤ l*δ := le_mul_of_one_le_left hd hl
  have hc2 : l*δ ≤ l := mul_le_of_le_one_right hl0 hd1
  let f (s : Finset (Fin k)) (a : Fin k) := if a = i then D else if a ∈ s then g a else I
  have hf (s : Finset (Fin k)) (a) : unitBound (f s a) := by
    unfold f
    split
    · exact hD
    split
    · exact hg a
    · exact hI
  have hw (s : Finset (Fin k)) (hi : i ∉ s) :
      count (f s) ≤ (l*δ)^s.card * avg D + l^s.card * (3 * s.card * ξ) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [pairing i _ (f ∅) (fun _ _ => rfl)]
      simp only [card_empty, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      apply avg_mono
      intro t
      have hu := complete_unit i (f ∅) (fun a _ => hf ∅ a) t
      rw [show f ∅ i = D by simp [f]]
      exact mul_le_of_le_one_right (hD t).1 hu.2
    | @insert j s hj ih =>
      have hji : j ≠ i := fun he => hi (mem_insert.mpr (.inl he.symm))
      have hs : i ∉ s := fun him => hi (mem_insert_of_mem him)
      have step : count (f (insert j s)) ≤ (l*δ) * count (f s) + 3 * ξ := by
        rw [pairing j _ (f s) (fun a ha => by simp [f, ha]),
            pairing j (f s) (f s) (fun _ _ => rfl),
            show f (insert j s) j = g j by simp [f, hji],
            show f s j = I by simp [f, hji, hj]]
        rcases hmix j hji with he|he
        · rw [he]
          exact hslot j (f s) (hf s)
        rw [he]
        have hw : 0 ≤ avg (fun t => I t * complete j (f s) t) := by
          apply (avg_const (G := G) 0).ge.trans
          exact avg_mono fun t => mul_nonneg (hI t).1
            (complete_unit j (f s) (fun a _ => hf s a) t).1
        simp only [mul_assoc δ, avg_mul δ]
        exact (mul_le_mul_of_nonneg_right hc1 hw).trans
          (le_add_of_nonneg_right (by positivity))
      have he := mul_le_mul_of_nonneg_right hc2
        (show 0 ≤ l^s.card * (3 * (s.card : ℝ) * ξ) by positivity)
      have he' := le_mul_of_one_le_left (show 0 ≤ 3*ξ by positivity)
        (one_le_pow₀ hl (n := s.card + 1))
      rw [card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, pow_succ, pow_succ]
      rw [pow_succ] at he'
      linarith only [step, mul_le_mul_of_nonneg_left (ih hs) hc, he, he']
  have h := hw (univ.erase i) (notMem_erase i univ)
  rw [pairing i _ g (fun a ha => by simp [f, ha]),
    show f (univ.erase i) i = D by simp [f], card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin] at h
  exact h

/-- The approximation and partition estimate are external inputs. One
may choose a different partition for each completion. Only functions
of its step approximant V are needed as tests on that partition. -/
def Approx (k : ℕ) (A I : G → ℝ) (c ξ : ℝ) :=
  ∀ (j : Fin k) (g : Fin k → G → ℝ), (∀ a, unitBound (g a)) →
    ∃ V : G → ℝ, unitBound V ∧ avg (fun t => |complete j g t - V t|) ≤ ξ ∧
      ∀ (U : ℝ) (w : ℝ → ℝ), (∀ t, 0 ≤ w (V t) ∧ w (V t) ≤ U) →
        avg (fun t => (A t - c * I t) * w (V t)) ≤ U * ξ

theorem slot_of_approx (A I : G → ℝ) (c ξ : ℝ) (hA : unitBound A) (hI : unitBound I)
    (hc : 0 ≤ c) (hc2 : c ≤ 2) (ha : Approx k A I c ξ) :
    SlotBound k A I c ξ := by
  intro j g hg
  obtain ⟨V, hv, herr, hu⟩ := ha j g hg
  have hb (t : G) : |A t - c * I t| ≤ 2 := by
    have h0 := mul_nonneg hc (hI t).1
    have h1 := mul_le_of_le_one_right hc (hI t).2
    exact abs_le.mpr ⟨by linarith [(hA t).1], by linarith [(hA t).2]⟩
  exact one_slot A I _ V c ξ hb herr (by simpa using hu 1 id hv)

/-- Produce the signed deficit, approximation, upper estimate and cut
inequality used by Tail.contradiction. The universal quantifier on D
permits a cut chosen after T. All averages unfold to finite weighted
sums with weight mass G. -/
theorem tail_inputs (hk : 0 < k) (A I : G → ℝ) (δ l ξ τ U : ℝ)
    (hA : unitBound A) (hI : unitBound I) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hl : 1 ≤ l) (hl2 : l ≤ 2) (hl3 : l^(k-1) ≤ 3) (hx : 0 ≤ ξ)
    (hU : U = 4 * δ^(k-1)) (hsmall : U * ((l-1)*δ) ≤ τ/64)
    (hgap : k * τ ≤ count (k := k) (fun _ t => δ * I t) - count (k := k) (fun _ => A))
    (ha : Approx k A I (l*δ) ξ) :
    ∃ T V : G → ℝ, unitBound T ∧ unitBound V ∧
      τ ≤ avg (fun t => (δ * I t - A t) * T t) ∧
      avg (fun t => |T t - V t|) ≤ ξ ∧
      avg (fun t => (-(δ * I t - A t)) * (U - min (V t) U)) ≤ U*ξ + τ/64 ∧
      ∀ D : G → ℝ, unitBound D →
        avg (fun t => D t * T t) ≤ 3/4 * avg (fun t => D t * U) + 9*k*ξ := by
  let B : G → ℝ := fun t => δ * I t
  obtain ⟨i, s, _, hstart⟩ := signed hk A B τ hgap
  let g := mix A B s
  have hB : unitBound B := fun t =>
    ⟨mul_nonneg hd (hI t).1, (mul_le_of_le_one_right hd (hI t).2).trans hd1⟩
  have hg (j) : unitBound (g j) := by
    unfold g mix
    split
    · exact hA
    · exact hB
  have hm (j) (_ : j ≠ i) : g j = A ∨ g j = B := by
    unfold g mix
    split <;> simp
  obtain ⟨V, hv, herr, hu⟩ := ha i g hg
  refine ⟨complete i g, V, complete_unit i g (fun j _ => hg j), hv,
    hstart, herr, ?_, ?_⟩
  · have hu0 : 0 ≤ U := hU ▸ (by positivity : 0 ≤ 4 * δ^(k-1))
    have hw (t : G) : 0 ≤ U - min (V t) U ∧ U - min (V t) U ≤ U :=
      ⟨sub_nonneg.mpr (min_le_right _ _), sub_le_self _ (le_min (hv t).1 hu0)⟩
    have hh := hu U (fun v => U - min v U) hw
    have hpt (t : G) : (-(δ * I t - A t)) * (U - min (V t) U) ≤
        (A t - l*δ*I t) * (U - min (V t) U) + τ/64 := by
      have hW := mul_le_mul_of_nonneg_right (hI t).2 (hw t).1
      rw [one_mul] at hW
      have hp := mul_le_mul_of_nonneg_right (hW.trans (hw t).2)
        (mul_nonneg (sub_nonneg.mpr hl) hd)
      linarith only [hp.trans hsmall]
    apply (avg_mono hpt).trans
    have hadd (f : G → ℝ) (c : ℝ) : avg (fun t => f t + c) = avg f + c := by
      conv => rhs; rhs; rw [← avg_const (G := G) c]
      simp only [avg, mul_add, sum_add_distrib]
    rw [hadd]
    exact add_le_add_left hh _
  · intro D hD
    have h0 : 0 ≤ l := zero_le_one.trans hl
    have hs := slot_of_approx A I (l*δ) ξ hA hI (mul_nonneg h0 hd)
      ((mul_le_of_le_one_right h0 hd1).trans hl2) ha
    apply (iterate i g D A I δ l ξ hD hI hg hm hd hd1 hl hx hs).trans
    have hD0 : 0 ≤ avg D := (avg_const (G := G) 0).ge.trans (avg_mono fun t => (hD t).1)
    have he : avg (fun t => D t * U) = U * avg D := by
      simp_rw [mul_comm _ U]
      exact avg_mul U D
    have h1 := mul_le_mul_of_nonneg_right hl3
      (mul_nonneg (pow_nonneg hd (k-1)) hD0)
    have h2 := mul_le_mul_of_nonneg_right hl3
      (show 0 ≤ 3 * (↑(k-1 : ℕ) : ℝ) * ξ by positivity)
    have h3 := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr (Nat.sub_le k 1)) hx
    rw [he, hU, mul_pow]
    linarith only [h1, h2, h3]

#print axioms pairing
#print axioms complete_unit
#print axioms signed
#print axioms one_slot
#print axioms iterate
#print axioms slot_of_approx
#print axioms tail_inputs

end
end Scales.Upper.Completion
