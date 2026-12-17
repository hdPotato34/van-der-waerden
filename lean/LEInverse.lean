import LESpec
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Inverting the step range. The threshold constant is the reciprocal
of the two-thirds power of the constant for the step range. -/
namespace Scales.Convolution.Num
open Real

private theorem inverse_choice {C : ℝ} (hC : (27 * log 2/8)^(1/3:ℝ) < C) :
    0 < C ∧ 0 < sqrt (1 / C^3) ∧ sqrt (1 / C^3) < sqrt (8/(27 * log 2)) := by
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have h : 0 < 27 * log 2 / 8 := by positivity
  have h0 := (Real.rpow_pos_of_pos h (1/3:ℝ)).trans hC
  refine ⟨h0, by positivity, Real.sqrt_lt_sqrt (by positivity) ?_⟩
  have h3 := pow_lt_pow_left₀ hC (Real.rpow_nonneg h.le _) (by decide : (3:ℕ) ≠ 0)
  rw [← Real.rpow_mul_natCast h.le, show (1/3:ℝ)*(↑(3:ℕ):ℝ)=1 by norm_num, Real.rpow_one] at h3
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem inverse_step {C : ℝ} {d k : ℕ} (hC : 0 < C) (hd : exp 1 ≤ (d:ℝ))
    (hk : exp (C*(log (log (d:ℝ)))^(2/3:ℝ)) ≤ (k:ℝ)) :
    (d:ℝ) ≤ exp (exp (sqrt (1/C^3) * sqrt ((log k)^3))) := by
  have hd1 : 1 < (d:ℝ) := (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 1)).trans_le hd
  have hld := log_pos hd1
  have hll : 0 ≤ log (log (d:ℝ)) := by
    apply Real.log_nonneg
    exact (Real.le_log_iff_exp_le (zero_lt_one.trans hd1)).mpr hd
  have hlog : C * (log (log (d:ℝ)))^(2/3:ℝ) ≤ log (k:ℝ) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hk)).mpr hk
  have hcube := pow_le_pow_left₀ (by positivity) hlog 3
  rw [mul_pow, ← Real.rpow_mul_natCast hll,
    show (2/3:ℝ)*(↑(3:ℕ):ℝ)=2 by norm_num, Real.rpow_two] at hcube
  rw [← Real.log_le_iff_le_exp (zero_lt_one.trans hd1), ← Real.log_le_iff_le_exp hld,
    ← Real.sqrt_mul (by positivity), one_div]
  apply Real.le_sqrt_of_sq_le
  exact (le_inv_mul_iff₀ (by positivity)).mpr hcube

variable {f : ℤ → Bool}

/-- Every sufficiently large step has vanishing relative discrepancy, uniformly
over all starts and all lengths above the explicit threshold. -/
theorem InfiniteGood.inverse (h : InfiniteGood f)
    (C : ℝ) (hC : (27 * log 2/8)^(1/3:ℝ) < C) (ε : ℝ) (he : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ k : ℕ,
      exp (C*(log (log (d:ℝ)))^(2/3:ℝ)) ≤ (k:ℝ) → ∀ a : ℤ,
      |Scales.Balance.score (fun i : Fin k => a + (i.val:ℤ)*(d:ℤ)) f| ≤ ε * k := by
  obtain ⟨h0,hc,hc'⟩ := inverse_choice hC
  let c := sqrt (1 / C^3)
  obtain ⟨k₀,hk₀⟩ := h c hc' ε he
  obtain ⟨d₀,hd₀⟩ := exists_nat_gt (exp (exp (c * sqrt ((log k₀)^3))))
  refine ⟨d₀,?_⟩
  intro d hd k hk a
  have hd' := hd₀.trans_le (show (d₀:ℝ) ≤ d by exact_mod_cast hd)
  have hd1 : exp 1 ≤ (d:ℝ) :=
    (Real.exp_le_exp.mpr (Real.one_le_exp (mul_nonneg hc.le (sqrt_nonneg _)))).trans hd'.le
  have hd2 : 1 ≤ d := by
    exact_mod_cast (show (1:ℝ) ≤ d from (Real.one_le_exp zero_le_one).trans hd1)
  have hstep := inverse_step h0 hd1 hk
  have hlen : k₀ ≤ k := by
    by_contra! hlt
    have hmono := log_le_log ((Real.exp_pos _).trans_le hk)
      (show (k:ℝ) ≤ k₀ by exact_mod_cast hlt.le)
    exact hd'.not_ge (hstep.trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
        (pow_le_pow_left₀ (log_natCast_nonneg _) hmono _)) hc.le))))
  exact hk₀ k hlen a d hd2 hstep

/-- Uniformity in the start also holds for each fixed positive step. -/
theorem InfiniteGood.fixed (h : InfiniteGood f) (d : ℕ) (hd : 1 ≤ d)
    (ε : ℝ) (he : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ a : ℤ,
      |Scales.Balance.score (fun i : Fin k => a + (i.val:ℤ)*(d:ℤ)) f| ≤ ε * k := by
  let c := sqrt (8/(27*log 2)) / 2
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hc' : 0 < sqrt (8/(27*log 2)) := by positivity
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨k₁,hk₁⟩ := h c (by unfold c; linarith) ε he
  obtain ⟨k₂,hk₂⟩ := exists_nat_gt (exp (max 1 ((d:ℝ)/c)))
  refine ⟨max k₁ k₂,?_⟩
  intro k hk a
  obtain ⟨hl,hr⟩ := max_le_iff.mp hk
  apply hk₁ k hl a d hd
  have hexp := hk₂.le.trans (show (k₂:ℝ) ≤ k by exact_mod_cast hr)
  have hlog := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hexp)).mpr hexp
  obtain ⟨h1,hdc⟩ := max_le_iff.mp hlog
  have h3 : log (k:ℝ) ≤ sqrt ((log (k:ℝ))^3) :=
    Real.le_sqrt_of_sq_le (pow_le_pow_right₀ h1 (by decide))
  have h4 : (d:ℝ) ≤ c * sqrt ((log (k:ℝ))^3) := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (hdc.trans h3)
  have h5 (x : ℝ) : x ≤ exp x := by linarith [Real.add_one_le_exp x]
  exact h4.trans ((h5 _).trans (h5 _))

end Scales.Convolution.Num
