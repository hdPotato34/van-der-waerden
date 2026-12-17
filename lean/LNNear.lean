import LNSign

/-! The two adjacent bands have a common conditional sign budget. -/
namespace Scales.Convolution.Num
open Real Finset

def nearExp (u : ℕ) := 6*(u+1)^8+1000*u

variable {u : ℕ}

theorem near_gap (hu : 65536 ≤ u) :
    nearExp u+4+2*u^4+u*2+u ≤ 6*(u+2)^8 := by
  have h4 : u ≤ u^4 := Nat.le_self_pow (by decide) _
  have h5 : 65536*u^4 ≤ u^5 := ratio hu 4
  have h7 := monoPow hu (by decide : 5 ≤ 7)
  have hstep : (u+1)^8 + u^7 ≤ (u+2)^8 := by
    have he : (u+1)^7 ≤ (u+2)^7 := Nat.pow_le_pow_left (by omega) _
    have he' : u^7 ≤ (u+1)^7 := Nat.pow_le_pow_left (by omega) _
    calc
      _ ≤ (u+1)^8 + (u+1)^7 := Nat.add_le_add_left he' _
      _ = (u+1)^7*(u+2) := by ring
      _ ≤ (u+2)^7*(u+2) := Nat.mul_le_mul_right _ he
      _ = _ := by ring
  unfold nearExp
  omega

theorem near_tail (hu : 65536 ≤ u) {D k : ℕ} {ε : ℝ}
    (hk : K (u+2) ≤ (k:ℝ)*(2:ℝ)^u)
    (hD : 0 < D) (hD' : D ≤ 2^(2*u^4)) (he : 1/(2:ℝ)^u ≤ ε) :
    8 * (2:ℝ)^(nearExp u) ≤ ε^2 * k / (2*(D:ℝ)) := by
  have hl : (2:ℝ)^(nearExp u+4+2*u^4+u*2) ≤ k := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < (2:ℝ)^u by positivity)).mp
    rw [← pow_add]
    refine le_trans ?_ hk
    unfold K
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (near_gap hu)
  refine (tail_size he hl).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hD') (by positivity))

theorem near_budget_log (hu : 65536 ≤ u) {ι : Type} (A : Finset ι)
    (ε : ι → ℝ) (k D : ι → ℕ)
    (hc : log A.card ≤ (2:ℝ)^(nearExp u))
    (hk : ∀ d ∈ A, K (u+2) ≤ (k d:ℝ)*(2:ℝ)^u)
    (hD : ∀ d ∈ A, 0 < D d) (hD' : ∀ d ∈ A, D d ≤ 2^(2*u^4))
    (he : ∀ d ∈ A, 1/(2:ℝ)^u ≤ ε d) :
    ∑ d ∈ A, 2 * signTail (ε d) (k d) (D d) ≤ 1/2 := by
  let x := 8 * (2:ℝ)^(nearExp u)
  have hm := exp_budget hc (one_le_pow₀ (by norm_num)) le_rfl
  calc
    _ ≤ ∑ _d ∈ A, 4 * exp (-x) := by
      apply sum_le_sum
      intro d hd
      have ht := near_tail hu (hk d hd) (hD d hd) (hD' d hd) (he d hd)
      rw [signTail, ← mul_assoc, neg_mul, neg_div, show (2:ℝ)*2=4 by norm_num]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ht)) (by norm_num)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      unfold x
      linarith

#print axioms sign_budget
#print axioms near_budget_log
end Scales.Convolution.Num
