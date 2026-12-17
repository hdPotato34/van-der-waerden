import DEntGrid

/-! A uniform polynomial bound for the concrete joint rank. -/
noncomputable section
namespace Scales.Double.Initial
open Entropy Real

theorem rank_polynomial {M α : ℝ} (hM : 2 ≤ M) (hα : 0 < α)
    (hαM : 1/α ≤ M) : (rankBound M α : ℝ) + 5 ≤ M^100 := by
  have hm : 1 ≤ M := by linarith
  have hm0 : 0 < M := by linarith
  have hd : (depth M α : ℝ) ≤ 405*M := by
    have h0 : 4*level M α ≤ 404*M := by
      unfold level
      have h1 := log_le_sub_one_of_pos (show 0 < 100/α by positivity)
      linarith [show 100/α = 100*(1/α) by ring]
    apply (Nat.cast_le.mpr (Nat.ceil_mono h0)).trans
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 404*M)]
  have hp : (probes M α : ℝ) ≤ 2000000000 * M^5 := by
    have he : 10000*M*(depth M α : ℝ)^2/α^2 ≤ 10000*M*(405*M)^2*M^2 := by
      rw [div_eq_mul_one_div,← one_div_pow]
      gcongr
    apply (Nat.cast_le.mpr (Nat.ceil_mono he)).trans
    have ht : 1 ≤ M^5 := one_le_pow₀ hm
    linarith only [ht,Nat.ceil_lt_add_one (by positivity : 0 ≤ 10000*M*(405*M)^2*M^2)]
  have hh : 16 * probes M α * M ≤ 16 * (2000000000*M^5) * M := by gcongr
  apply le_trans (add_le_add_left (Nat.cast_le.mpr (Nat.ceil_mono hh)) 5)
  calc
    _ ≤ 40000000000 * M^6 := by
      have ht : 1 ≤ M^6 := one_le_pow₀ hm
      linarith only [ht,Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*(2000000000*M^5)*M)]
    _ ≤ M^94 * M^6 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_trans (by norm_num : (40000000000:ℝ) ≤ 2^94)
        (pow_le_pow_left₀ (by norm_num) hM _)
    _ = M^100 := (pow_add _ 94 6).symm

#print axioms rank_polynomial
end Scales.Double.Initial
