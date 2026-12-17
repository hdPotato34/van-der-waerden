import LNGridGrowth

/-! Passing from the integer parameter bands to arbitrary progression lengths. -/
noncomputable section
namespace Scales.Convolution.Num
open Real
open scoped Classical

theorem K_cover_at {j k : ℕ} (hk : K j ≤ k) :
    ∃ u, j ≤ u ∧ K u ≤ k ∧ k < K (u+1) := by
  have h : ∃ i, k < K (i+1) := by
    have hh : k+1 ≤ (k+1)^8 := Nat.le_self_pow (by decide) _
    exact ⟨k, lt_trans (by omega : k < 6*(k+1)^8) Nat.lt_two_pow_self⟩
  let u := Nat.find h
  have hu : k < K (u+1) := Nat.find_spec h
  refine ⟨u,?_,?_,hu⟩
  · by_contra! h'
    exact hu.not_ge ((K_mono h').trans hk)
  · cases e : u with
    | zero => exact (K_mono (Nat.zero_le _)).trans hk
    | succ i =>
      have hi : i < Nat.find h := by change i < u; omega
      exact le_of_not_gt (Nat.find_min h hi)

theorem K_cover (j : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ u, j ≤ u ∧ 65536 ≤ u ∧ K u ≤ k ∧ k < K (u+1) := by
  refine ⟨K (max j 65536), fun _ hk => ?_⟩
  obtain ⟨u,hu,h1,h2⟩ := K_cover_at hk
  exact ⟨u, (le_max_left _ _).trans hu, (le_max_right _ _).trans hu, h1, h2⟩

theorem coefficient_cover {c : ℝ} (hc : c < sqrt (8/(27*log 2))) :
    ∃ i : ℕ, ∀ u : ℕ, i ≤ u → ∀ a : ℝ, a ≤ 49 →
      c < (1-a/(u:ℝ))*sqrt (8/(27*log 2)) := by
  let C := sqrt (8/(27*log 2))
  have hC : 0 ≤ C := sqrt_nonneg _
  have hδ : 0 < C - c := sub_pos.mpr hc
  obtain ⟨i,hi⟩ := exists_nat_gt (49*C/(C-c))
  refine ⟨i+1, fun u hu a ha => ?_⟩
  have hu0 : 0 < (u:ℝ) := by exact_mod_cast (by omega : 0 < u)
  have h1 := hi.trans_le (show (i:ℝ) ≤ u by exact_mod_cast (by omega : i ≤ u))
  have h2 := (div_lt_iff₀ hδ).mp h1
  have h3 : a*C/(u:ℝ) < C-c := by
    rw [div_lt_iff₀ hu0, mul_comm (C-c)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha hC) h2
  change c < (1-a/(u:ℝ))*C
  rw [sub_mul, one_mul,div_mul_eq_mul_div]
  linarith

theorem A_cover {c : ℝ} (hc : c < sqrt (8/(27*log 2))) (j : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ u, j ≤ u ∧ 65536 ≤ u ∧ K (u+3) ≤ k ∧ k < K (u+4) ∧
      exp (exp (c*sqrt ((log k)^3))) < (A (u+1):ℝ) := by
  obtain ⟨i,hi⟩ := coefficient_cover hc
  obtain ⟨k₀,hk₀⟩ := K_cover (i+j+65536+3)
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨v,hv,_,h1,h2⟩ := hk₀ k hk
  let u := v-3
  have hu : 65536 ≤ u := by unfold u; omega
  rw [show v=u+3 by unfold u; omega] at h1 h2
  refine ⟨u, by unfold u; omega, hu, h1, h2, ?_⟩
  have hk2 : 2 ≤ k := le_trans (Nat.le_self_pow (by positivity : 6*(u+3)^8 ≠ 0) _) h1
  have hA : 1 < (A (u+1):ℝ) := by
    exact_mod_cast (show 1 < A (u+1) by rw [A_next hu]; exact one_lt_pow₀ (by decide) (by positivity))
  have hlog : 0 < log (k:ℝ) := log_pos (by exact_mod_cast (show 1 < k by omega))
  rw [← lt_log_iff_exp_lt (zero_lt_one.trans hA), ← lt_log_iff_exp_lt (log_pos hA)]
  refine lt_of_lt_of_le ?_ (A_growth hu hk2 h2.le)
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right (hi u (by unfold u; omega) 49 le_rfl) (by positivity)

#print axioms K_cover
#print axioms A_cover
end Scales.Convolution.Num
