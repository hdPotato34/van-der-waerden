import DEntPrepRadius

/-! An explicit polynomial bound for the preparation budget. -/

noncomputable section
namespace Scales.Double.Records
open Finset Scales.Upper Real
open scoped Classical BigOperators


def prepCost (n : ℕ) (M b α : ℝ) := (2+M+b+1/α)^((n+2)^16)

namespace Budget

variable {n : ℕ} {x M b α B : ℝ}

theorem power_room (n : ℕ) (h : 2 ≤ x) :
    8 + n + 8*x ≤ x^(n+5) := by
  have h₀ : 0 ≤ x := by linarith
  have hn : (n:ℝ)+1 ≤ x^n := by
    have h' : n+1 ≤ 2^n := Nat.lt_two_pow_self
    have h'' : (n:ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast h'
    exact h''.trans (pow_le_pow_left₀ (by norm_num) h _)
  have h₄ : 16 ≤ x^4 := (by norm_num : (16:ℝ) ≤ 2^4).trans
    (pow_le_pow_left₀ (by norm_num) h _)
  rw [pow_add,pow_succ' x 4]
  apply le_trans _ (mul_le_mul hn (mul_le_mul_of_nonneg_left h₄ h₀) (by positivity)
    (by positivity))
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : (0:ℝ) ≤ _),Nat.cast_nonneg (α:=ℝ) n]

theorem exponent_room (n : ℕ) :
    (40*n+(n+5))*(256*(n+1))+1 ≤ (n+2)^16 := by
  rw [show (16:ℕ) = 14+2 by decide,pow_add]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 14))
  ring_nf
  omega

theorem global_size (n : ℕ) (hx : 2 ≤ x) :
    2*size n (x^(n+5)) ≤ x^((n+2)^16) := by
  have hb : boost ≤ x^40 := pow_le_pow_left₀ (by norm_num) hx _
  have hn : 0 ≤ x := by linarith
  have hn' : 0 ≤ boost := zero_le_one.trans boost_one
  unfold size
  apply (mul_le_mul hx
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn' hb n) (by positivity : 0 ≤ x^(n+5)))
      (256*(n+1))) (by positivity) hn).trans
  rw [← pow_mul,← pow_add,← pow_mul,← pow_succ']
  exact pow_le_pow_right₀ (by linarith) (exponent_room n)

theorem initial (n : ℕ) (hm : 1 ≤ M) (hb : 2 ≤ b) (ha : 0 < α) :
    ∃ B, 8 ≤ B ∧ (n:ℝ) ≤ B ∧ b ≤ B ∧
      M + size n B ≤ prepCost n M b α ∧ exp M * exp (-B) ≤ α/8 := by
  let x := 2+M+b+1/α
  let B := x^(n+5)
  have ha' : 0 ≤ 1/α := by positivity
  have hx : 2 ≤ x := by dsimp [x]; linarith
  have hr : 8+n+8*(2+M+b+1/α) ≤ B := power_room n hx
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h8 : 8 ≤ B := by linarith
  refine ⟨B,h8,by linarith,by linarith,?_,?_⟩
  · have h' : M ≤ size n B := (show M ≤ B by linarith).trans (size_ge n (by linarith))
    apply le_trans _ (global_size n hx)
    change M+size n B ≤ 2*size n B
    linarith
  · rw [← exp_add,show M + -B = -(B-M) by ring,exp_neg,inv_le_comm₀ (exp_pos _) (by positivity),
      inv_div]
    have h : 8/α = 8*(1/α) := by ring
    linarith [add_one_le_exp (B-M)]

end Budget
end Scales.Double.Records
