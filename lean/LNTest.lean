import LNStairCost

/-! Number of tests on the two adjacent levels sharing a fixed suffix. -/
namespace Scales.Convolution.Num
open Real Finset

variable {u : ℕ}

private theorem test_factor (hu : 65536 ≤ u) :
    32*((u:ℝ)+2)*(1+log (K (u+3))) ≤ (2:ℝ)^(1000*u) := by
  have h1 : log (K (u+3)) ≤ (↑(6*(u+3)^8:ℕ):ℝ) := by
    rw [K,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    exact mul_le_of_le_one_right (by positivity)
      (by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)])
  have h2 : 1 + 6*(u+3)^8 ≤ 2^3 * (2^(u+2))^8 := by
    have h := Nat.pow_le_pow_left (show u+3 ≤ 2^(u+2) from Nat.lt_two_pow_self) 8
    have : 0 < (u+3)^8 := by positivity
    omega
  have he : 32*(u+2)*(1+6*(u+3)^8) ≤ 2^(1000*u) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left 32
      (Nat.lt_two_pow_self.le : u+2 ≤ 2^(u+2))) h2).trans ?_
    rw [show (32:ℕ)=2^5 by decide, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine (mul_le_mul_of_nonneg_left (add_le_add_right h1 1)
    (show 0 ≤ 32*((u:ℝ)+2) by positivity)).trans ?_
  exact_mod_cast he

theorem testCost_log (hu : 65536 ≤ u) :
    log (testCost u : ℝ) ≤ (2:ℝ)^(nearExp u) := by
  let k := K (u+3)
  let W := (K (u+1):ℝ)
  let A := (1+log k)*W
  have hk : 2 ≤ k := Nat.le_self_pow (by positivity) _
  have hk0 : 0 < k := by omega
  have hW : 1 ≤ W := by unfold W; exact_mod_cast K_pos _
  have hlog := log_natCast_nonneg k
  have hA : 1+log k ≤ A := le_mul_of_one_le_right (by positivity) hW
  have h1 : 1 ≤ A := by linarith
  have hu1 : 0 ≤ (u:ℝ)+2 := by positivity
  have h2 : log (↑(u+1:ℕ):ℝ) ≤ ((u:ℝ)+2)*A := by
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_right hu1 h1)
    push_cast
    linarith
  have h3 : log (↑(k+1:ℕ):ℝ) ≤ ((u:ℝ)+2)*A := by
    have ht := log_le_log (show 0 < (↑(k+1:ℕ):ℝ) by positivity)
      (show (↑(k+1:ℕ):ℝ) ≤ 2*k by exact_mod_cast (show k+1 ≤ 2*k by omega))
    rw [log_mul (by norm_num) (by positivity)] at ht
    refine ht.trans (le_trans ?_ (le_mul_of_one_le_left (zero_le_one.trans h1)
      (by linarith : (1:ℝ) ≤ u+2)))
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  let S := Icc 65536 (u+1)
  have hp : 0 < ∏ j ∈ S, stairCost j k := prod_pos fun _ _ => stairCost_pos _ _
  have h4 : log (↑(∏ j ∈ S, stairCost j k):ℝ) ≤ ((u:ℝ)+2)*(16*A) := by
    rw [Nat.cast_prod, log_prod (by intro j _; exact_mod_cast (stairCost_pos j k).ne')]
    have hs : S.card ≤ u+2 := by unfold S; rw [Nat.card_Icc]; omega
    refine le_trans (sum_le_sum (g := fun _ => 16*A) ?_) ?_
    · intro j hj
      rw [show 16*A = 16*(1+log k)*W by unfold A; ring]
      exact stairCost_log (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hk
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  have hm : log (testCost u : ℝ) ≤ 32*((u:ℝ)+2)*(1+log k)*W := by
    change log (↑((u+1)*(k+1)*(∏ j ∈ S, stairCost j k):ℕ):ℝ) ≤ _
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity),
      Nat.cast_mul, log_mul (by positivity) (by positivity)]
    rw [mul_assoc _ (1+log k) W]
    change _ ≤ 32*((u:ℝ)+2)*A
    have hpos := mul_nonneg hu1 (zero_le_one.trans h1)
    linarith
  refine hm.trans ((mul_le_mul_of_nonneg_right (test_factor hu) (zero_le_one.trans hW)).trans ?_)
  unfold nearExp W K
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_comm]

theorem near_budget (hu : 65536 ≤ u) {ι : Type} (A : Finset ι)
    (ε : ι → ℝ) (k D : ι → ℕ)
    (hc : A.card ≤ testCost u)
    (hk : ∀ d ∈ A, K (u+2) ≤ (k d:ℝ)*(2:ℝ)^u)
    (hD : ∀ d ∈ A, 0 < D d) (hD' : ∀ d ∈ A, D d ≤ 2^(2*u^4))
    (he : ∀ d ∈ A, 1/(2:ℝ)^u ≤ ε d) :
    ∑ d ∈ A, 2 * signTail (ε d) (k d) (D d) ≤ 1/2 := by
  refine near_budget_log hu A ε k D ?_ hk hD hD' he
  by_cases h : A.card = 0
  · rw [h, Nat.cast_zero, log_zero]
    positivity
  exact (log_le_log (by positivity) (by exact_mod_cast hc)).trans (testCost_log hu)

#print axioms near_budget
end Scales.Convolution.Num
