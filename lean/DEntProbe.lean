import DEntKernel

/-!
# The two experiments

Observe Wᵢ = (Zᵢ + V, Aᵢ), with independent marked draws (Zᵢ,Aᵢ)
from μ and a single marked draw (V,R) from ν. Equivalently Wᵢ is the
probe translated by the observed sum X in the public sample experiment.
The reference likelihood is summed over V with counting measure. The
normalization and marginal of R cancel from the reference conditional,
and are accounted for by subtracting the cost of the empty history.
-/

noncomputable section
namespace Scales.Double.Entropy
open Finset Real

variable {G A B : Type} [Fintype G] [AddCommGroup G] [Fintype A] [Fintype B]
variable {μ : G × A → ℝ} {ν : G × B → ℝ} {j : ℕ}

def marginal (ν : G × B → ℝ) (b : B) := ∑ v, ν (v,b)

def condEntropy (ν : G × B → ℝ) := entropy ν - entropy (marginal ν)

def joint (μ : G × A → ℝ) (ν : G × B → ℝ) (x : (G × A) × B) :=
  ∑ v, ν (v,x.2) * draw μ x.1 v

def conv (K : G → ℝ) (P : (G × A) × B → ℝ) (x : (G × A) × B) :=
  ∑ d, K d * P ((x.1.1 - d, x.1.2), x.2)

def history (μ : G × A → ℝ) (ν : G × B → ℝ) (w : Word G A j) (b : B) :=
  ∑ v, ν (v,b) * likelihood μ w v

def forecast (μ : G × A → ℝ) (ν : G × B → ℝ) (w : Word G A j) (b : B) (z : G × A) :=
  history μ ν w b * (evidence μ (Fin.cons z w) / evidence μ w)

def cost (μ : G × A → ℝ) (ν : G × B → ℝ) (j : ℕ) (b : B) :=
  ∑ w : Word G A j, atom (history μ ν w b) (evidence μ w)

omit [AddCommGroup G] in
theorem marginal_law (hν : Law ν) : Law (marginal ν) where
  nn _ := sum_nonneg fun _ _ => hν.nn _
  total := by
    simp only [marginal]
    rw [sum_comm, ← Fintype.sum_prod_type ν, hν.total]

theorem joint_law (hμ : Law μ) (hν : Law ν) : Law (joint μ ν) where
  nn _ := sum_nonneg fun _ _ => mul_nonneg (hν.nn _) (hμ.nn _)
  total := by
    rw [Fintype.sum_prod_type, sum_comm, ← (marginal_law hν).total]
    apply sum_congr rfl
    intro b _
    simp only [joint]
    rw [sum_comm]
    simp_rw [← mul_sum, (draw_law hμ _).total, mul_one]
    rfl

theorem conv_law {K : G → ℝ} {P : (G × A) × B → ℝ} (hK : Law K) (hP : Law P) :
    Law (conv K P) where
  nn _ := sum_nonneg fun _ _ => mul_nonneg (hK.nn _) (hP.nn _)
  total := by
    simp only [conv]
    rw [sum_comm, ← hK.total]
    apply sum_congr rfl
    intro d _
    have he : ∑ x : (G × A) × B, P ((x.1.1 - d, x.1.2), x.2) = 1 := by
      rw [← hP.total]
      exact Fintype.sum_equiv (((Equiv.subRight d).prodCongr (Equiv.refl A)).prodCongr
        (Equiv.refl B)) _ _ fun _ => rfl
    rw [← mul_sum, he, mul_one]

theorem history_nn (hμ : Law μ) (hν : Law ν) (w : Word G A j) (b : B) :
    0 ≤ history μ ν w b :=
  sum_nonneg fun _ _ => mul_nonneg (hν.nn _) (likelihood_nn hμ _ _)

theorem history_ac (hμ : Law μ) (hν : Law ν) (w : Word G A j) (b : B)
    (h : 0 < history μ ν w b) : 0 < evidence μ w := by
  apply sum_support (p := fun v => ν (v,b) * likelihood μ w v)
    (fun _ _ => likelihood_nn hμ _ _) _ h
  intro v _ hv
  exact pos_of_mul_pos_right hv (hν.nn _)

omit [Fintype B] in
theorem history_cons_sum (hμ : Law μ) (ν : G × B → ℝ) (w : Word G A j) (b : B) :
    ∑ z : G × A, history μ ν (Fin.cons z w) b = history μ ν w b := by
  simp only [history, likelihood_cons]
  rw [sum_comm]
  simp_rw [← mul_sum, (draw_law hμ _).total, mul_one]

theorem evidence_cons_sum (hμ : Law μ) (w : Word G A j) :
    ∑ z : G × A, evidence μ (Fin.cons z w) = evidence μ w := by
  simp only [evidence, likelihood_cons]
  rw [sum_comm]
  simp_rw [← mul_sum, (draw_law hμ _).total, mul_one]

omit [Fintype B] in
theorem history_project (hμ : Law μ) (ν : G × B → ℝ) (j : ℕ) (b : B) (z : G × A) :
    ∑ w : Word G A j, history μ ν (Fin.cons z w) b = joint μ ν (z,b) := by
  simp only [history, likelihood_cons]
  rw [sum_comm]
  simp_rw [← mul_sum, ← sum_mul, likelihood_total hμ, one_mul]
  rfl

omit [Fintype A] [Fintype B] in
theorem forecast_eq (μ : G × A → ℝ) (ν : G × B → ℝ) (w : Word G A j) (b : B) (z : G × A) :
    forecast μ ν w b z =
      ∑ v, ∑ t, ν (v,b) * (likelihood μ w v * posterior μ w t) * draw μ z t := by
  simp only [forecast, history, evidence, likelihood_cons, posterior, sum_over, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro t _
  ring

omit [Fintype B] in
theorem forecast_project (μ : G × A → ℝ) (ν : G × B → ℝ) (j : ℕ) (b : B) (z : G × A) :
    ∑ w : Word G A j, forecast μ ν w b z = conv (kernel μ j) (joint μ ν) (z,b) := by
  simp only [forecast_eq, conv, joint, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  apply Fintype.sum_equiv (Equiv.subRight v)
  intro t
  rw [← sum_mul, ← mul_sum, posterior_avg]
  change ν (v,b) * kernel μ j (t-v) * μ (z.1-t,z.2) =
    kernel μ j (t-v) * (ν (v,b) * μ (z.1-(t-v)-v,z.2))
  rw [show z.1-(t-v)-v = z.1-t by abel]
  ring

theorem forecast_nn (hμ : Law μ) (hν : Law ν) (w : Word G A j) (b : B) (z : G × A) :
    0 ≤ forecast μ ν w b z :=
  mul_nonneg (history_nn hμ hν _ _) (div_nonneg (evidence_nn hμ _) (evidence_nn hμ _))

theorem forecast_ac (hμ : Law μ) (hν : Law ν) (w : Word G A j) (b : B) (z : G × A)
    (h : 0 < history μ ν (Fin.cons z w) b) : 0 < forecast μ ν w b z := by
  have hw : 0 < history μ ν w b := by
    rw [← history_cons_sum hμ]
    exact sum_pos' (fun _ _ => history_nn hμ hν _ _) ⟨z, mem_univ _, h⟩
  exact mul_pos hw (div_pos (history_ac hμ hν _ _ h) (history_ac hμ hν _ _ hw))

theorem kernel_conv_ac (hμ : Law μ) (hν : Law ν) (j : ℕ) (x : (G × A) × B)
    (h : 0 < joint μ ν x) : 0 < conv (kernel μ j) (joint μ ν) x := by
  obtain ⟨z,b⟩ := x
  rw [← history_project hμ ν j] at h
  rw [← forecast_project]
  exact sum_support (fun _ _ => forecast_nn hμ hν _ _ _)
    (fun _ _ => forecast_ac hμ hν _ _ _) h

theorem cost_step (hμ : Law μ) (hν : Law ν) (j : ℕ) (b : B) :
    ∑ z : G × A, atom (joint μ ν (z,b)) (conv (kernel μ j) (joint μ ν) (z,b)) ≤
      cost μ ν (j+1) b - cost μ ν j b := by
  have h (z : G × A) :
      atom (joint μ ν (z,b)) (conv (kernel μ j) (joint μ ν) (z,b)) ≤
      ∑ w : Word G A j, atom (history μ ν (Fin.cons z w) b) (forecast μ ν w b z) := by
    rw [← history_project hμ ν j, ← forecast_project]
    exact log_sum (fun _ _ => history_nn hμ hν _ _)
      (fun _ _ => forecast_nn hμ hν _ _ _) (fun _ _ => forecast_ac hμ hν _ _ _)
  apply (sum_le_sum (s := univ) (fun z _ => h z)).trans_eq
  rw [sum_comm, cost, cost, sum_cons, ← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  exact chain (fun _ => history_nn hμ hν _ _) (fun _ => evidence_nn hμ _)
    (fun _ => history_ac hμ hν _ _) (history_cons_sum hμ ν w b) (evidence_cons_sum hμ w)

end Scales.Double.Entropy
