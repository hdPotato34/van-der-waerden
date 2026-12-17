import DEntKL

/-!
# Entropy cost of a shift kernel

Send a sample to its posterior shift. If the sample is drawn from the
input law this gives the canonical kernel. If instead its locations are
uniformized independently of all letters, translation equivariance gives
a uniform output. Data processing now costs only j times the one-letter
divergence. On impossible histories the channel outputs a uniform shift.
-/

noncomputable section
namespace Scales.Double.Entropy
open Finset Real

variable {I J : Type} [Fintype I] [Fintype J]

def uniform (I : Type) [Fintype I] (_ : I) : ℝ := (Fintype.card I : ℝ)⁻¹

theorem uniform_law (I : Type) [Fintype I] [Nonempty I] : Law (uniform I) where
  nn _ := by unfold uniform; positivity
  total := by simp [uniform, Fintype.card_ne_zero]

theorem atom_prod {p q r s : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpq : 0 < p → 0 < q) (hrs : 0 < r → 0 < s) :
    atom (p*r) (q*s) = atom p q * r + p * atom r s := by
  rcases hp.eq_or_lt with h | h
  · simp [← h]
  rcases hr.eq_or_lt with h' | h'
  · simp [← h']
  rw [atom, atom, atom, log_mul h.ne' h'.ne', log_mul (hpq h).ne' (hrs h').ne']
  ring

def send (p : I → ℝ) (T : I → J → ℝ) (y : J) := ∑ x, p x * T x y

theorem send_law {p : I → ℝ} {T : I → J → ℝ} (hp : Law p) (hT : ∀ x, Law (T x)) :
    Law (send p T) where
  nn _ := sum_nonneg fun x _ => mul_nonneg (hp.nn _) ((hT x).nn _)
  total := by
    simp only [send]
    rw [sum_comm]
    simp_rw [← mul_sum, (hT _).total, mul_one, hp.total]

theorem data_processing {p q : I → ℝ} {T : I → J → ℝ} (hp : Law p) (hq : Law q)
    (hac : ∀ x, 0 < p x → 0 < q x) (hT : ∀ x, Law (T x)) :
    kl (send p T) (send q T) ≤ kl p q := by
  have he (y : J) : atom (send p T y) (send q T y) ≤ ∑ x, atom (p x) (q x) * T x y := by
    apply (log_sum (s := univ) (p := fun x => p x * T x y) (q := fun x => q x * T x y)
      (fun x _ => mul_nonneg (hp.nn _) ((hT x).nn _))
      (fun x _ => mul_nonneg (hq.nn _) ((hT x).nn _))
      (fun x _ h => mul_pos (hac x (pos_of_mul_pos_left h ((hT x).nn _)))
        (pos_of_mul_pos_right h (hp.nn _)))).trans_eq
    exact sum_congr rfl fun x _ => atom_mul (hp.nn x) (hac x) ((hT x).nn y)
  apply (sum_le_sum (s := univ) (fun y _ => he y)).trans_eq
  rw [sum_comm]
  simp_rw [← mul_sum, (hT _).total, mul_one]
  rfl



variable {G A B : Type} [Fintype G] [AddCommGroup G] [Fintype A] [Fintype B]
variable {μ : G × A → ℝ} {ν : G × B → ℝ} {j : ℕ}

def flat (μ : G × A → ℝ) (z : G × A) := marginal μ z.2 / Fintype.card G

omit [AddCommGroup G] in
theorem flat_law [Nonempty G] (h : Law μ) : Law (flat μ) where
  nn z := div_nonneg ((marginal_law h).nn z.2) (by positivity)
  total := by
    rw [Fintype.sum_prod_type]
    simp [flat, ← sum_over, (marginal_law h).total, Fintype.card_ne_zero]

omit [AddCommGroup G] in
theorem flat_ac [Nonempty G] (h : Law μ) (z : G × A) (hz : 0 < μ z) : 0 < flat μ z :=
  div_pos (sum_pos' (fun _ _ => h.nn _) ⟨z.1, mem_univ _, hz⟩) (by positivity)

omit [AddCommGroup G] in
theorem kl_flat [Nonempty G] (h : Law μ) :
    kl μ (flat μ) = log (Fintype.card G) - condEntropy μ := by
  have he (z : G × A) : atom (μ z) (flat μ z) =
      μ z * log (μ z) - μ z * log (marginal μ z.2) + μ z * log (Fintype.card G) := by
    rcases (h.nn z).eq_or_lt with hz | hz
    · simp [← hz]
    have hm : 0 < marginal μ z.2 := sum_pos' (fun _ _ => h.nn _) ⟨z.1, mem_univ _, hz⟩
    rw [atom, flat, log_div hm.ne' (by positivity)]
    ring
  have ha : (∑ z, μ z * log (marginal μ z.2)) =
      ∑ a, marginal μ a * log (marginal μ a) := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [← sum_mul, marginal]
  simp only [kl, he, sum_add_distrib, sum_sub_distrib, ha, ← sum_mul, h.total,
    condEntropy, entropy]
  ring

def samples (μ : G × A → ℝ) (j : ℕ) (w : Word G A j) := likelihood μ w 0

theorem samples_law (h : Law μ) (j : ℕ) : Law (samples μ j) :=
  ⟨fun _ => likelihood_nn h _ _, likelihood_total h j 0⟩

omit [Fintype G] [Fintype A] in
theorem samples_cons (μ : G × A → ℝ) (w : Word G A j) (z : G × A) :
    samples μ (j+1) (Fin.cons z w) = samples μ j w * μ z := by
  simp [samples, likelihood_cons, draw]

theorem samples_ac (h : Law μ) (w : Word G A j) (hw : 0 < samples μ j w) :
    0 < samples (flat μ) j w := by
  unfold samples likelihood draw at hw ⊢
  apply prod_pos
  intro i hi
  apply flat_ac h
  by_contra! hn
  have hz := le_antisymm hn (h.nn _)
  exact hw.ne' (prod_eq_zero (f := fun i => μ ((w i).1 - 0, (w i).2)) hi hz)

theorem samples_kl (h : Law μ) (j : ℕ) :
    kl (samples μ j) (samples (flat μ) j) = j * (log (Fintype.card G) - condEntropy μ) := by
  rw [← kl_flat h]
  induction j with
  | zero => simp [kl, atom, samples, likelihood]
  | succ j ih =>
    rw [kl, sum_cons]
    simp only [samples_cons, atom_prod ((samples_law h _).nn _) (h.nn _)
      (samples_ac h _) (flat_ac h _), sum_add_distrib, ← sum_mul, ← mul_sum, h.total,
      (samples_law h _).total, mul_one, one_mul]
    rw [← kl, ← kl, ih, Nat.cast_succ, add_mul, one_mul]

end Scales.Double.Entropy
