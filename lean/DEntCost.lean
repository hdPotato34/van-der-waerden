import DEntData

/-!
# Entropy of the canonical kernel

The reference experiment produces uniform output by translation
equivariance. At impossible histories we complete it by a uniform draw.
-/

noncomputable section
namespace Scales.Double.Entropy
open Finset Real

variable {G A B : Type} [Fintype G] [AddCommGroup G] [Fintype A] [Fintype B]
variable {μ : G × A → ℝ} {ν : G × B → ℝ} {j : ℕ}

open scoped Classical

def channel (μ : G × A → ℝ) (j : ℕ) (w : Word G A j) (v : G) :=
  if evidence μ w = 0 then uniform G v else posterior μ w v

theorem channel_law (h : Law μ) (w : Word G A j) : Law (channel μ j w) := by
  by_cases he : evidence μ w = 0
  · unfold channel
    simp only [he, ite_true]
    exact uniform_law G
  · constructor
    · intro v
      simpa [channel, he] using posterior_nn h w v
    · simp only [channel, he, ite_false, posterior, ← sum_over]
      exact div_self he

theorem send_samples (h : Law μ) (j : ℕ) :
    send (samples μ j) (channel μ j) = kernel μ j := by
  funext d
  apply sum_congr rfl
  intro w _
  by_cases he : evidence μ w = 0
  · have hz : likelihood μ w 0 = 0 :=
      le_antisymm ((le_evidence h w 0).trans_eq he) (likelihood_nn h w 0)
    simp only [samples, hz, zero_mul]
  · simp [samples, channel, he]

omit [Fintype A] in
theorem shift_channel (μ : G × A → ℝ) (w : Word G A j) (v t : G) :
    channel μ j (shift v w) t = channel μ j w (t-v) := by
  simp only [channel, posterior, shift_likelihood, shift_evidence, uniform]

omit [Fintype A] in
theorem shift_flat (μ : G × A → ℝ) (w : Word G A j) (v : G) :
    samples (flat μ) j (shift v w) = samples (flat μ) j w := by
  rw [samples, shift_likelihood, samples]
  rfl

theorem send_flat (h : Law μ) (j : ℕ) :
    send (samples (flat μ) j) (channel μ j) = uniform G := by
  let f := send (samples (flat μ) j) (channel μ j)
  have he (t : G) : f t = f 0 := by
    unfold f send
    rw [← Equiv.sum_comp (shift t)]
    simp only [shift_flat, shift_channel, sub_self]
  have hs : (∑ t, f t) = 1 := (send_law (samples_law (flat_law h) j) (channel_law h)).total
  simp_rw [he, sum_const, card_univ, nsmul_eq_mul] at hs
  funext t
  change f t = _
  rw [he, uniform, ← one_div]
  exact (eq_div_iff (by positivity : (Fintype.card G : ℝ) ≠ 0)).mpr (by rwa [mul_comm])

theorem kernel_kl (h : Law μ) (j : ℕ) :
    kl (kernel μ j) (uniform G) ≤ j * (log (Fintype.card G) - condEntropy μ) := by
  have hd := data_processing (samples_law h j) (samples_law (flat_law h) j)
    (samples_ac h) (channel_law h)
  rwa [send_samples h, send_flat h, samples_kl h] at hd

#print axioms kernel_kl

end Scales.Double.Entropy
