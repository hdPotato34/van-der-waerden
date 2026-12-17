import DEnt
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel

/-!
# The canonical shift kernel of a marked input

A word of j probes consists of independent marked draws, all translated
by a common hidden shift v. The likelihood of v is normalized across
the group to give the posterior under a uniform prior. We use probability
masses for the kernel, so it acts by a sum without normalization.
-/

noncomputable section
namespace Scales.Double.Entropy
open Finset Real

variable {G A B : Type} [Fintype G] [AddCommGroup G] [Fintype A] [Fintype B]
variable {μ : G × A → ℝ} {ν : G × B → ℝ} {j : ℕ}

abbrev Word (G A : Type) (j : ℕ) := Fin j → G × A

def draw (μ : G × A → ℝ) (z : G × A) (v : G) := μ (z.1 - v, z.2)

def likelihood (μ : G × A → ℝ) (w : Word G A j) (v : G) := ∏ i, draw μ (w i) v

def evidence (μ : G × A → ℝ) (w : Word G A j) := ∑ v, likelihood μ w v

def posterior (μ : G × A → ℝ) (w : Word G A j) (v : G) :=
  likelihood μ w v / evidence μ w

def kernel (μ : G × A → ℝ) (j : ℕ) (d : G) :=
  ∑ w : Word G A j, likelihood μ w 0 * posterior μ w d

def smooth (μ : G × A → ℝ) (m : ℕ) (d : G) :=
  (∑ j ∈ range m, kernel μ j d) / m

omit [AddCommGroup G] in
theorem sum_cons (f : Word G A (j+1) → ℝ) :
    ∑ w, f w = ∑ w : Word G A j, ∑ z : G × A, f (Fin.cons z w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (n := j) (fun _ => G × A)) f,
    Fintype.sum_prod_type, sum_comm]
  rfl

omit [Fintype G] [Fintype A] in
theorem likelihood_cons (μ : G × A → ℝ) (z : G × A) (w : Word G A j) (v : G) :
    likelihood μ (Fin.cons z w) v = likelihood μ w v * draw μ z v := by
  simp [likelihood, Fin.prod_univ_succ, mul_comm]

theorem draw_law (h : Law μ) (v : G) : Law (fun z => draw μ z v) where
  nn _ := h.nn _
  total := by
    rw [← h.total]
    exact Fintype.sum_equiv ((Equiv.subRight v).prodCongr (Equiv.refl A)) _ _ fun _ => rfl

theorem likelihood_nn (h : Law μ) (w : Word G A j) (v : G) : 0 ≤ likelihood μ w v :=
  prod_nonneg fun _ _ => h.nn _

theorem likelihood_total (h : Law μ) (j : ℕ) (v : G) :
    ∑ w : Word G A j, likelihood μ w v = 1 := by
  induction j with
  | zero => simp [likelihood]
  | succ j ih =>
    rw [sum_cons]
    simp_rw [likelihood_cons, ← mul_sum, (draw_law h v).total, mul_one, ih]

theorem evidence_nn (h : Law μ) (w : Word G A j) : 0 ≤ evidence μ w :=
  sum_nonneg fun _ _ => likelihood_nn h _ _

theorem le_evidence (h : Law μ) (w : Word G A j) (v : G) :
    likelihood μ w v ≤ evidence μ w :=
  single_le_sum (f := likelihood μ w) (fun _ _ => likelihood_nn h _ _) (mem_univ v)

theorem posterior_nn (h : Law μ) (w : Word G A j) (v : G) : 0 ≤ posterior μ w v :=
  div_nonneg (likelihood_nn h w v) (evidence_nn h w)

theorem kernel_law (h : Law μ) (j : ℕ) : Law (kernel μ j) where
  nn d := sum_nonneg fun w _ => mul_nonneg (likelihood_nn h w 0) (posterior_nn h w d)
  total := by
    simp only [kernel]
    rw [sum_comm, ← likelihood_total h j 0]
    apply sum_congr rfl
    intro w _
    rw [← mul_sum]
    rcases (likelihood_nn h w 0).eq_or_lt with hz | hz
    · rw [← hz, zero_mul]
    have he := hz.trans_le (le_evidence h w 0)
    simp only [posterior, ← sum_over]
    change likelihood μ w 0 * (evidence μ w / evidence μ w) = _
    rw [div_self he.ne', mul_one]

theorem smooth_law (h : Law μ) {m : ℕ} (hm : 0 < m) : Law (smooth μ m) where
  nn d := div_nonneg (sum_nonneg fun j _ => (kernel_law h j).nn d) (by positivity)
  total := by
    simp only [smooth, ← sum_over]
    rw [sum_comm]
    simp [(kernel_law h _).total, hm.ne']

theorem kernel_zero (μ : G × A → ℝ) (d : G) :
    kernel μ 0 d = (Fintype.card G : ℝ)⁻¹ := by
  simp [kernel, posterior, evidence, likelihood]

def shift (v : G) : Equiv.Perm (Word G A j) :=
  (Equiv.refl _).arrowCongr ((Equiv.addRight v).prodCongr (Equiv.refl A))

omit [Fintype G] [Fintype A] in
theorem shift_likelihood (μ : G × A → ℝ) (w : Word G A j) (v t : G) :
    likelihood μ (shift v w) t = likelihood μ w (t-v) := by
  apply prod_congr rfl
  intro i _
  change μ ((w i).1 + v - t, (w i).2) = μ ((w i).1 - (t-v), (w i).2)
  rw [show (w i).1 + v - t = (w i).1 - (t-v) by abel]

omit [Fintype A] in
theorem shift_evidence (μ : G × A → ℝ) (w : Word G A j) (v : G) :
    evidence μ (shift v w) = evidence μ w :=
  Fintype.sum_equiv (Equiv.subRight v) _ _ fun t => shift_likelihood μ w v t

/-- Averaging the reference posterior after sampling with shift v gives
a translate of a fixed kernel. -/
theorem posterior_avg (μ : G × A → ℝ) (j : ℕ) (v t : G) :
    ∑ w : Word G A j, likelihood μ w v * posterior μ w t = kernel μ j (t-v) := by
  rw [← Equiv.sum_comp (shift v)]
  simp only [posterior, shift_likelihood, shift_evidence, sub_self, kernel]

theorem kernel_symm (μ : G × A → ℝ) (j : ℕ) (d : G) :
    kernel μ j (-d) = kernel μ j d := by
  rw [← zero_sub, ← posterior_avg μ j d 0, kernel]
  apply sum_congr rfl
  intro w _
  rw [posterior, posterior, mul_div_assoc', mul_div_assoc', mul_comm]

end Scales.Double.Entropy
