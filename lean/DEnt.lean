import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Finite relative entropy

We use real probability masses throughout. Every use of relative entropy
requires absolute continuity, since the log at zero is totalized in Lean.
-/

noncomputable section
namespace Scales.Double.Entropy
open Finset Real

variable {I : Type} [Fintype I]

omit [Fintype I] in
lemma sum_over (s : Finset I) (p : I → ℝ) (q : ℝ) :
    (∑ i ∈ s, p i) / q = ∑ i ∈ s, p i / q := by
  simp only [div_eq_mul_inv, sum_mul]

structure Law (p : I → ℝ) : Prop where
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

def atom (p q : ℝ) := p * (log p - log q)

def kl (p q : I → ℝ) := ∑ i, atom (p i) (q i)

def entropy (p : I → ℝ) := -(∑ i, p i * log (p i))

@[simp] theorem atom_zero (q : ℝ) : atom 0 q = 0 := by simp [atom]

theorem atom_mul {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 < p → 0 < q) (ht : 0 ≤ t) :
    atom (p*t) (q*t) = atom p q * t := by
  rcases hp.eq_or_lt with h | h
  · simp [← h]
  rcases ht.eq_or_lt with h' | h'
  · simp [← h']
  rw [atom, atom, log_mul h.ne' h'.ne', log_mul (hq h).ne' h'.ne']
  ring

omit [Fintype I] in
theorem sum_support {s : Finset I} {p q : I → ℝ} (hq : ∀ i ∈ s, 0 ≤ q i)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i)
    (h : 0 < ∑ i ∈ s, p i) : 0 < ∑ i ∈ s, q i := by
  apply sum_pos' hq
  by_contra! hn
  exact h.not_ge (sum_nonpos fun i hi => le_of_not_gt fun h' => (hn i hi).not_gt (hac i hi h'))

theorem atom_lower {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    p - q ≤ atom p q := by
  rcases hp.eq_or_lt with he | he
  · rw [← he, atom_zero]
    exact sub_nonpos.mpr hq
  have hl := Real.log_le_sub_one_of_pos (div_pos (h he) he)
  rw [log_div (h he).ne' he.ne', le_sub_iff_add_le, le_div_iff₀ he] at hl
  unfold atom
  linarith

omit [Fintype I] in
/-- The log-sum inequality, including null fibres. -/
theorem log_sum {s : Finset I} {p q : I → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i) :
    atom (∑ i ∈ s, p i) (∑ i ∈ s, q i) ≤ ∑ i ∈ s, atom (p i) (q i) := by
  let P := ∑ i ∈ s, p i
  let Q := ∑ i ∈ s, q i
  rcases (sum_nonneg hp).eq_or_lt with h | h
  · have hz := (sum_eq_zero_iff_of_nonneg hp).mp h.symm
    rw [← h, atom_zero, sum_eq_zero (fun i hi => by rw [hz i hi, atom_zero])]
  have hP : 0 < P := h
  have hQ : 0 < Q := sum_support hq hac h
  have aux (i : I) (hi : i ∈ s) :
      p i - q i * (P/Q) + p i * (log P - log Q) ≤ atom (p i) (q i) := by
    have hdiv := div_pos hP hQ
    have ha := atom_lower (hp i hi) (mul_nonneg (hq i hi) hdiv.le)
      (fun h' => mul_pos (hac i hi h') hdiv)
    rcases (hp i hi).eq_or_lt with he | he
    · rw [← he, atom_zero] at ha
      simpa [← he] using ha
    rw [atom, log_mul (hac i hi he).ne' hdiv.ne', log_div hP.ne' hQ.ne'] at ha
    unfold atom
    linarith
  have hs := sum_le_sum aux
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul] at hs
  change P - Q * (P/Q) + atom P Q ≤ _ at hs
  rwa [mul_div_cancel₀ _ hQ.ne', sub_self, zero_add] at hs

theorem kl_nonneg {p q : I → ℝ} (hp : Law p) (hq : Law q)
    (hac : ∀ i, 0 < p i → 0 < q i) : 0 ≤ kl p q := by
  have hs := log_sum (s := univ) (p := p) (q := q)
    (fun i _ => hp.nn i) (fun i _ => hq.nn i) (fun i _ => hac i)
  simpa [kl, atom, hp.total, hq.total] using hs

/-- Chain rule for one history, allowing histories impossible under either law. -/
theorem chain {p q : I → ℝ} {P Q : ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hac : ∀ i, 0 < p i → 0 < q i) (hP : ∑ i, p i = P) (hQ : ∑ i, q i = Q) :
    ∑ i, atom (p i) (P * (q i / Q)) = (∑ i, atom (p i) (q i)) - atom P Q := by
  have he (i : I) : atom (p i) (P * (q i / Q)) =
      atom (p i) (q i) - p i * (log P - log Q) := by
    rcases (hp i).eq_or_lt with h | h
    · simp [← h]
    have hP' : 0 < P := h.trans_le (hP ▸ single_le_sum (s := univ) (f := p)
      (fun a _ => hp a) (mem_univ i))
    have hQ' : 0 < Q := (hac i h).trans_le (hQ ▸ single_le_sum (s := univ) (f := q)
      (fun a _ => hq a) (mem_univ i))
    rw [atom, atom, log_mul hP'.ne' (div_pos (hac i h) hQ').ne', log_div (hac i h).ne' hQ'.ne']
    ring
  simp_rw [he, sum_sub_distrib, ← sum_mul, hP]
  rfl

theorem atom_avg {m : ℕ} (hm : 0 < m) {p : ℝ} {q : ℕ → ℝ}
    (hp : 0 ≤ p) (hq : ∀ i, 0 ≤ q i) (hac : ∀ i, 0 < p → 0 < q i) :
    atom p ((∑ i ∈ range m, q i) / m) ≤
      (∑ i ∈ range m, atom p (q i)) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ht := inv_pos.mpr hm'
  have hs := log_sum (s := range m) (p := fun _ => p * (m:ℝ)⁻¹)
    (q := fun i => q i * (m:ℝ)⁻¹) (fun _ _ => mul_nonneg hp ht.le)
    (fun i _ => mul_nonneg (hq i) ht.le)
    (fun i _ hi => mul_pos (hac i ((mul_pos_iff_of_pos_right ht).mp hi)) ht)
  simp only [sum_const, card_range, nsmul_eq_mul, ← sum_mul,
    atom_mul hp (hac _) ht.le] at hs
  rw [mul_left_comm, mul_inv_cancel₀ hm'.ne', mul_one] at hs
  simpa only [div_eq_mul_inv] using hs

end Scales.Double.Entropy
