import DDelete
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Signed sums and substitution with a numerical bound on integer coefficients. -/
noncomputable section
namespace Scales.Double.Delete
open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] {s t : Finset G} {x : G} {a b : ℝ}

def Budget (b : ℝ) (s : Finset G) (x : G) : Prop :=
  ∃ c : G → ℤ, (∑ y ∈ s, |(c y : ℝ)|) ≤ b ∧ (∑ y ∈ s, c y • y) = x

theorem Budget.weaken (h : Budget a s x) (hab : a ≤ b) : Budget b s x := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,hc.trans hab,he⟩

theorem Budget.mono (h : Budget a s x) (hst : s ⊆ t) : Budget a t x := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨fun y => if y ∈ s then c y else 0,?_,?_⟩
  · rw [← sum_subset hst (by intro i _ hi; simp [hi])]
    exact le_trans (le_of_eq (sum_congr rfl fun i hi => by simp [hi])) hc
  · rw [← sum_subset hst (by intro i _ hi; simp [hi])]
    exact (sum_congr rfl fun i hi => by simp [hi]).trans he

theorem Budget.of_mem (hx : x ∈ s) (hb : 1 ≤ b) : Budget b s x := by
  refine ⟨fun y => if y = x then 1 else 0,?_,?_⟩
  · simp [apply_ite, hx, hb]
  · simp [ite_smul,hx]

theorem SignedSpan.budget (h : SignedSpan s x) : Budget s.card s x := by
  obtain ⟨p,hp,q,hq,e⟩ := h
  refine ⟨fun y => (if y ∈ p then 1 else 0) - (if y ∈ q then 1 else 0),?_,?_⟩
  · apply le_trans _ (show (∑ _y ∈ s, (1:ℝ)) ≤ s.card by simp)
    refine sum_le_sum fun y _ => ?_
    by_cases hy : y ∈ p <;> by_cases hy' : y ∈ q <;> simp [hy,hy']
  · rw [e]
    simp only [sub_smul,ite_smul,one_smul,zero_smul,sum_sub_distrib,← sum_filter,
      filter_mem_eq_inter,inter_eq_right.mpr hp,inter_eq_right.mpr hq]

theorem Budget.subst (h : Budget a s x) (ht : ∀ y ∈ s, Budget b t y)
    (hb : 0 ≤ b) : Budget (a*b) t x := by
  obtain ⟨c,hc,he⟩ := h
  have hall : ∀ y, ∃ d : G → ℤ, y ∈ s →
      (∑ z ∈ t, |(d z : ℝ)|) ≤ b ∧ (∑ z ∈ t, d z • z) = y := by
    intro y
    by_cases hy : y ∈ s
    · obtain ⟨d,hd⟩ := ht y hy
      exact ⟨d,fun _ => hd⟩
    · exact ⟨0,fun h => (hy h).elim⟩
  choose d hd using hall
  refine ⟨fun z => ∑ y ∈ s, c y * d y z,?_,?_⟩
  · simp only [Int.cast_sum,Int.cast_mul]
    calc
      _ ≤ ∑ z ∈ t, ∑ y ∈ s, |(c y : ℝ) * (d y z : ℝ)| :=
        sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
      _ = ∑ y ∈ s, |(c y : ℝ)| * ∑ z ∈ t, |(d y z : ℝ)| := by
        rw [sum_comm]
        simp only [abs_mul,mul_sum]
      _ ≤ ∑ y ∈ s, |(c y : ℝ)| * b := sum_le_sum fun y hy =>
        mul_le_mul_of_nonneg_left (hd y hy).1 (abs_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hc hb
  · simp only [sum_smul,mul_smul]
    rw [sum_comm,← he]
    exact sum_congr rfl fun y hy => by rw [← smul_sum,(hd y hy).2]

end Scales.Double.Delete
