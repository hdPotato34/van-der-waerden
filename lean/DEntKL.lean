import DEntProbe

/-!
# Relative entropy of canonical smoothing for arbitrary independent inputs

The two inputs may each have a random label. All laws, including the
convolution kernel, are counting masses. The sum is retained in the
joint law. The right-hand side costs the entropy deficit of V given R.
-/

noncomputable section
namespace Scales.Double.Entropy
open Finset Real

variable {G A B : Type} [Fintype G] [AddCommGroup G] [Fintype A] [Fintype B]
variable {μ : G × A → ℝ} {ν : G × B → ℝ} {j : ℕ}

theorem cost_end (hμ : Law μ) (hν : Law ν) (j : ℕ) (b : B) :
    cost μ ν j b ≤ ∑ v, ν (v,b) * log (ν (v,b)) := by
  have h (w : Word G A j) :
      atom (history μ ν w b) (evidence μ w) ≤
        ∑ v, (ν (v,b) * log (ν (v,b))) * likelihood μ w v := by
    apply (log_sum (s := univ) (p := fun v => ν (v,b) * likelihood μ w v)
      (q := likelihood μ w) (fun v _ => mul_nonneg (hν.nn _) (likelihood_nn hμ _ _))
      (fun v _ => likelihood_nn hμ _ _)
      (fun v _ hv => pos_of_mul_pos_right hv (hν.nn _))).trans_eq
    apply sum_congr rfl
    intro v _
    simpa [atom] using atom_mul (q := 1) (hν.nn (v,b)) (fun _ => one_pos)
      (likelihood_nn hμ w v)
  apply (sum_le_sum (s := univ) (fun w _ => h w)).trans_eq
  rw [sum_comm]
  simp_rw [← mul_sum, likelihood_total hμ, mul_one]

omit [Fintype B] in
theorem cost_start (μ : G × A → ℝ) (ν : G × B → ℝ) (b : B) :
    cost μ ν 0 b = atom (marginal ν b) (Fintype.card G) := by
  simp [cost, history, evidence, likelihood, marginal]

theorem kl_sum (hμ : Law μ) (hν : Law ν) (m : ℕ) :
    ∑ j ∈ range m, kl (joint μ ν) (conv (kernel μ j) (joint μ ν)) ≤
      log (Fintype.card G) - condEntropy ν := by
  have hb (b : B) :
      ∑ j ∈ range m, ∑ z : G × A, atom (joint μ ν (z,b))
        (conv (kernel μ j) (joint μ ν) (z,b)) ≤
          (∑ v, ν (v,b) * log (ν (v,b))) - atom (marginal ν b) (Fintype.card G) := by
    apply (sum_le_sum (s := range m) (fun j _ => cost_step hμ hν j b)).trans
    rw [sum_range_sub (fun j => cost μ ν j b), cost_start]
    exact sub_le_sub (cost_end hμ hν m b) le_rfl
  have hs := sum_le_sum (s := univ) (fun b _ => hb b)
  have he (j : ℕ) :
      kl (joint μ ν) (conv (kernel μ j) (joint μ ν)) =
        ∑ b, ∑ z : G × A, atom (joint μ ν (z,b))
          (conv (kernel μ j) (joint μ ν) (z,b)) := by
    rw [kl, Fintype.sum_prod_type, sum_comm]
  simp_rw [he]
  rw [sum_comm]
  apply hs.trans_eq
  rw [sum_sub_distrib, sum_comm]
  unfold condEntropy entropy
  rw [Fintype.sum_prod_type (α₁ := G)]
  simp only [atom, mul_sub, sum_sub_distrib, ← sum_mul, (marginal_law hν).total]
  ring

omit [Fintype A] [Fintype B] in
theorem conv_avg (K : ℕ → G → ℝ) (P : (G × A) × B → ℝ) (m : ℕ) (x : (G × A) × B) :
    conv (fun d => (∑ j ∈ range m, K j d) / m) P x =
      (∑ j ∈ range m, conv (K j) P x) / m := by
  simp only [conv, sum_over, sum_mul, div_mul_eq_mul_div]
  rw [sum_comm]

theorem smooth_ac (hμ : Law μ) (hν : Law ν) {m : ℕ} (hm : 0 < m)
    (x : (G × A) × B) (h : 0 < joint μ ν x) :
    0 < conv (smooth μ m) (joint μ ν) x := by
  unfold smooth
  rw [conv_avg]
  exact div_pos (sum_pos' (fun j _ => (kernel_conv_ac hμ hν j x h).le)
    ⟨0, mem_range.mpr hm, kernel_conv_ac hμ hν 0 x h⟩) (by positivity)

/-- Lemma 5, relative entropy bound. -/
theorem canonical_kl (hμ : Law μ) (hν : Law ν) {m : ℕ} (hm : 0 < m) :
    kl (joint μ ν) (conv (smooth μ m) (joint μ ν)) ≤
      (log (Fintype.card G) - condEntropy ν) / m := by
  apply le_trans _ (div_le_div_of_nonneg_right (kl_sum hμ hν m) (Nat.cast_nonneg _))
  simp only [kl]
  conv_rhs => rw [sum_comm, sum_over]
  apply sum_le_sum
  intro x _
  unfold smooth
  rw [conv_avg]
  exact atom_avg hm ((joint_law hμ hν).nn x)
    (fun j => (conv_law (kernel_law hμ j) (joint_law hμ hν)).nn x)
    (fun j => kernel_conv_ac hμ hν j x)

#print axioms canonical_kl
#print axioms smooth_ac

end Scales.Double.Entropy
