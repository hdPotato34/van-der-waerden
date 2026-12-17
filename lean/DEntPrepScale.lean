import DEntDeckStep

/-! One preparation step uses the threshold exp(−2B).
The larger child parameter absorbs the number of graph pieces. -/

noncomputable section
namespace Scales.Double.Records
open Finset Scales.Upper Real
open scoped Classical BigOperators

namespace Budget

variable {n H : ℕ} {U L B D : ℝ}

def boost : ℝ := 2^40

def slots (B : ℝ) := ⌈2^200 * (4*B)^4⌉₊

theorem boost_ge : 2*((Guard.A0:ℝ)+2)+4 ≤ boost := by
  norm_num [boost,Guard.A0]

theorem boost_one : 1 ≤ boost := by norm_num [boost]

theorem boost_ge' (h : 0 ≤ B) :
    (Guard.A0+2:ℝ)*(2*B)+4*B ≤ boost*B := by
  convert mul_le_mul_of_nonneg_right boost_ge h using 1
  ring

theorem pow_le_boost (h : 0 ≤ B) :
    (exp (2*B))^Guard.A0 ≤ exp (boost*B) := by
  rw [← exp_nat_mul]
  apply exp_le_exp.mpr
  linarith only [boost_ge' h,h]

theorem eligible (h : 0 ≤ B) : exp (-(boost*B)) ≤ 1/(exp (2*B))^Guard.A0 := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_boost h)

theorem expense (h : 8 ≤ B) :
    loss (exp (2*B)) (boost*B) ≤ exp (-(2*B)) := by
  have hn : 0 ≤ B := by linarith
  have hh : 2 ≤ exp (2*B) := by linarith [add_one_le_exp (2*B)]
  have he : (exp (2*B))^(Guard.A0+2)*exp (-(boost*B))*exp (2*B) ≤ exp (-(2*B)) := by
    rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp,Nat.cast_add, Nat.cast_ofNat]
    linarith only [boost_ge' hn]
  rw [exp_neg (2*B),← one_div] at he ⊢
  have he' := he.trans (one_div_le_one_div_of_le (by norm_num) hh)
  unfold loss
  apply le_of_mul_le_mul_right _ (exp_pos (2*B))
  rw [add_mul,one_div_mul_cancel (exp_pos _).ne']
  rw [show 1/(2*exp (2*B))*exp (2*B) = 1/2 by field_simp]
  linarith only [he']

theorem total (h : 8 ≤ B) (hn : (n:ℝ)+1 ≤ B) :
    ((n:ℝ)+1) * loss (exp (2*B)) (boost*B) ≤ exp (-B) := by
  have h' : (n:ℝ)+1 ≤ exp B := by linarith [add_one_le_exp B]
  apply (mul_le_mul_of_nonneg_left (expense h) (by positivity : 0 ≤ (n:ℝ)+1)).trans
  apply (mul_le_mul_of_nonneg_right h' (exp_pos _).le).trans_eq
  rw [← exp_add]
  congr 1
  ring

theorem slot_need (h : 8 ≤ B) :
    2^200 * (log (exp (2*B)) / log 2)^4 ≤ (slots B:ℝ) := by
  have hl : 1/2 ≤ log 2 := by
    have h' := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at h'
    linarith
  have hp : 0 < log 2 := by linarith
  have hb : 0 < B := by linarith
  apply le_trans _ (Nat.le_ceil _)
  rw [log_exp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_left hl hb.le]

theorem slot_one (h : 8 ≤ B) : 1 ≤ (slots B:ℝ) := by
  apply le_trans _ (Nat.le_ceil _)
  exact one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by linarith))

end Budget
end Scales.Double.Records
