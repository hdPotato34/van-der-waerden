import DTransportBatches
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The explicit loss of the shared bridge selection in propagation.tex. -/

noncomputable section
namespace Scales.Double.Transport
open Real

private theorem trial_tail {m : ℕ} {x γ : ℝ} (hx : 0 < x) (hg : 0 < γ)
    (hm : 10 * log (100*x/γ) ≤ m) :
    x*(4/100:ℝ)^m ≤ γ/100 := by
  have hl : 1 ≤ log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hh : (4/100:ℝ) ≤ exp (-1) := by
    have h := exp_le_exp.mpr (neg_le_neg hl)
    rw [exp_neg,exp_log (by norm_num)] at h
    linarith
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hh m) hx.le)
  rw [← exp_nat_mul]
  have he : (m:ℝ)*(-1) ≤ -log (100*x/γ) := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  apply le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) hx.le)
  rw [exp_neg,exp_log (by positivity)]
  exact le_of_eq (by field_simp)

theorem bridge_loss {J m : ℕ} {T Q η γ : ℝ} (hj : 1 ≤ J) (ht : 0 < T) (hq : 0 < Q)
    (hg : 0 < γ) (hη : 0 ≤ η) (hm : 10*log (100*T*J*Q/γ) ≤ m)
    (hcost : 1000*T*J^2*Q*m*η ≤ γ) : J*T*loss J m Q η ≤ γ/10 := by
  have hj' : 1 ≤ (J:ℝ) := by exact_mod_cast hj
  have hm' : 10*log (100*(T*J*Q)/γ) ≤ m := by simpa only [mul_assoc] using hm
  have h1 := trial_tail (by positivity) hg hm'
  have h2 := mul_le_mul_of_nonneg_left
    (show (J:ℝ)+1 ≤ 2*J by linarith) (by positivity : 0 ≤ T*J*Q*m*η)
  unfold loss
  linarith

#print axioms bridge_loss

end Scales.Double.Transport
