import DEntReference

/-! Explicit bounds for the reference box parameters. -/
noncomputable section
namespace Scales.Double.Records
open Scales.Upper.Return Real

theorem thin_exp {d δ : ℝ} (hd : 128 ≤ d) (h : exp (-d) ≤ δ) :
    exp (-(4*d)) ≤ thin δ := by
  have he : 128 ≤ exp d := by linarith [add_one_le_exp d]
  have hδ := (exp_pos _).trans_le h
  rw [thin, le_div_iff₀ (by norm_num)]
  apply (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
  rw [← exp_add, show -(4*d)+d = (3:ℕ)*(-d) by push_cast; ring, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le h _

theorem decay_exp {d δ : ℝ} (n : ℕ) (hd : 128 ≤ d) (h : exp (-d) ≤ δ) :
    exp (-(4^n*d)) ≤ decay n δ := by
  induction n generalizing d δ with
  | zero => simpa [decay]
  | succ n ih =>
    rw [decay, pow_succ, mul_assoc]
    exact ih (by linarith : 128 ≤ 4*d) (thin_exp hd h)

theorem retained_exp (n m : ℕ) {d δ : ℝ} (hd : 0 ≤ d) (h : exp (-d) ≤ δ) :
    exp (-(4^(n*m)*(d+128))) ≤ retained n δ m := by
  induction m with
  | zero =>
    simp only [retained, mul_zero, pow_zero, one_mul]
    exact (exp_le_exp.mpr (by linarith)).trans h
  | succ m ih =>
    rw [retained, Nat.mul_succ, add_comm (n*m), pow_add, mul_assoc]
    have he : 128 ≤ 4^(n*m)*(d+128) :=
      (show 128 ≤ d+128 by linarith).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    exact decay_exp n he ih

private theorem add_unit {b a k : ℕ} (hb : 2 ≤ b) (ha : a ≤ b^k) :
    a+1 ≤ b^(k+1) := by
  rw [pow_succ]
  have h : 1 ≤ b^k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact le_trans (by omega : a+1 ≤ b^k * 2) (Nat.mul_le_mul_left _ hb)

theorem widthCost_le (q L n : ℕ) :
    widthCost q L n ≤ ((q+1)*(L+2))^(100*(n+1)^4) := by
  let b := (q+1)*(L+2)
  have hb : 2 ≤ b := by unfold b; nlinarith
  have hn : n+1 ≤ b^(n+1) :=
    (Nat.lt_two_pow_self (n:=n)).trans_le
      ((Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hcount : count q L n ≤ b^(1+n+(n+1)*n+1) := by
    apply add_unit hb
    rw [pow_add, pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by unfold b; nlinarith)
      (Nat.pow_le_pow_left hb _)) (Nat.pow_le_pow_left hn _)
  have hfirst : 2*n+7 ≤ b^(n+1+3) := by
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul hn (Nat.pow_le_pow_left hb 3))
    omega
  have hK : factor n (count q L n) ≤
      b^(1+(n+1+3+(4*(n+1)+8+(1+n+(n+1)*n+1)*4)+1)) := by
    rw [pow_add b 1, pow_one]
    apply Nat.mul_le_mul hb
    apply add_unit hb
    rw [pow_add]
    apply Nat.mul_le_mul hfirst
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_left hcount _)
  have h₇ : 7 ≤ b^3 := by
    exact (by decide : 7 ≤ 2^3).trans (Nat.pow_le_pow_left hb _)
  unfold widthCost expense power
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul h₇ (Nat.pow_le_pow_left hK _)) _)
  rw [← pow_mul, ← pow_add, ← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  ring_nf
  omega

#print axioms widthCost_le
#print axioms retained_exp

theorem widthCost_real (q n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (widthCost q ⌈L⌉₊ n : ℝ) ≤ (2+q+L)^((n+2)^14) := by
  have h₀ : 1 ≤ (2:ℝ)+q+L := by linarith [Nat.cast_nonneg (α:=ℝ) q]
  have hb : ((q:ℝ)+1)*((⌈L⌉₊:ℝ)+2) ≤ (2+q+L)^3 := by
    rw [show (3:ℕ) = 1+2 by decide, pow_add, pow_one]
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    nlinarith [Nat.ceil_lt_add_one hL, Nat.cast_nonneg (α:=ℝ) q,
      mul_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ _) hL]
  have h := (Nat.cast_le (α := ℝ)).mpr (widthCost_le q ⌈L⌉₊ n)
  push_cast at h
  apply h.trans
  apply (pow_le_pow_left₀ (by positivity) hb _).trans
  rw [← pow_mul]
  apply pow_le_pow_right₀ h₀
  rw [show (14:ℕ) = 10+4 by decide, pow_add]
  rw [← mul_assoc]
  exact Nat.mul_le_mul ((by decide : 3*100 ≤ 2^10).trans (Nat.pow_le_pow_left (by omega) _))
    (Nat.pow_le_pow_left (by omega) _)

private theorem exponent_room (n : ℕ) : 2*(n*(n+1))+7 ≤ (n+2)^14 := by
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n+2) (by decide : 3 ≤ (14:ℕ)))
  ring_nf
  omega

theorem retained_real (n : ℕ) {L δ : ℝ} (hL : 0 ≤ L) (hd : exp (-L) ≤ δ) :
    log (1 / retained n δ (n+1)) ≤ (2:ℝ)^((n+2)^14) * (L+1) := by
  have h := retained_exp n (n+1) hL hd
  rw [one_div, log_inv]
  apply le_trans (neg_le_neg (log_le_log (exp_pos _) h))
  rw [log_exp, neg_neg]
  have he := exponent_room n
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he
  apply le_trans _ (mul_le_mul_of_nonneg_right hpow (by positivity))
  rw [pow_add, pow_mul (2:ℝ), show (2:ℝ)^2 = 4 by norm_num, show (2:ℝ)^7 = 128 by norm_num,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by norm_num) _)

#print axioms widthCost_real
#print axioms retained_real

end Scales.Double.Records
