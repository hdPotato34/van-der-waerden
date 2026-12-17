import MaskTrials

/-! The trial count and the simultaneous power budgets. -/
noncomputable section
namespace Scales.Upper.Mask

def eta : ℝ := 1/2^100

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4096 in
theorem parameters {p : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hp : 1/(a/2)^15000 ≤ (p:ℝ)) :
    16 < p ∧ ∃ u : ℕ, 4 ≤ eta * a^128 * (3/2)^u ∧
      (a/2)^15000 ≤ base^u ∧ 32^16/(p:ℝ) ≤ base^u := by
  let B := 2/a
  have hB : 2 ≤ B := (le_div_iff₀ ha).mpr (by linarith)
  have h1 : 1 ≤ B := by linarith
  have h0 : 0 < B := by linarith
  have hpinv : B^15000 ≤ (p:ℝ) := by
    simpa only [B, one_div, ← inv_pow, inv_div] using hp
  have h16 : (16:ℝ) < p := calc
    _ < (2:ℝ)^5 := by norm_num
    _ ≤ B^5 := pow_le_pow_left₀ (by norm_num) hB _
    _ ≤ B^15000 := pow_le_pow_right₀ h1 (by decide)
    _ ≤ _ := hpinv
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (one_le_pow₀ h1 (n := 128))
    (show (1:ℝ) < 3/2 by norm_num)
  have hx : (2:ℝ)^k ≤ B^224 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
    calc
      _ = ((2:ℝ)^4)^k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ ((3/2:ℝ)^7)^k := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ = ((3/2:ℝ)^k)^7 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (B^128)^7 := pow_le_pow_left₀ (by positivity) hk _
      _ = _ := by rw [← pow_mul, ← pow_mul]
  have hu : (2:ℝ)^(k+1) ≤ B^225 := by
    rw [pow_succ, show 225 = 224+1 by decide, pow_succ]
    exact mul_le_mul hx hB (by norm_num) (by positivity)
  have hbase : 16^(16*(k+1)) ≤ B^(14400:ℕ) := calc
    _ = ((2:ℝ)^(k+1))^64 := by
      rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul, ← pow_mul]
      rw [show 4 * (16 * (k + 1)) = (k+1)*64 by ring]
    _ ≤ (B^225)^64 := pow_le_pow_left₀ (by positivity) hu _
    _ = _ := by rw [← pow_mul]
  have ha0 : base^(k+1) = (16^(16*(k+1)) : ℝ)⁻¹ := by
    rw [base, one_div, ← pow_mul, inv_pow]
  refine ⟨by exact_mod_cast h16, k+1, ?_, ?_, ?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left hk'.le (by unfold eta; positivity))
    rw [mul_assoc, ← mul_pow, show a * B = 2 from mul_div_cancel₀ _ ha.ne']
    unfold eta
    norm_num
  · rw [ha0, show a/2 = B⁻¹ by unfold B; rw [inv_div], inv_pow]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (hbase.trans (pow_le_pow_right₀ h1 (by decide)))
  · rw [ha0, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ B^80 * B^14400 := mul_le_mul
        (by rw [show (32:ℝ) = 2^5 by norm_num, ← pow_mul]
            exact pow_le_pow_left₀ (by norm_num) hB _) hbase (by positivity) (by positivity)
      _ ≤ B^15000 := by rw [← pow_add]; exact pow_le_pow_right₀ h1 (by decide)
      _ ≤ _ := hpinv

#print axioms parameters
end Scales.Upper.Mask
