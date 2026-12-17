import DEntPrepScale

/-! Bounding the number of possible plans by their recorded budget. -/

noncomputable section
namespace Scales.Double.Records
open Finset Scales.Upper Real
open scoped Classical BigOperators

namespace Budget

variable {n H : ℕ} {U L B D : ℝ}

theorem ticket_cost (hl : 1 ≤ L) (hu : 0 ≤ U) (hh : U ≤ exp L) :
    1 + exp L * ⌈U⌉₊ ≤ exp (4*L) := by
  have he : 1 ≤ exp L := one_le_exp_iff.mpr (by linarith)
  have he' : (⌈U⌉₊:ℝ) ≤ 2*exp L := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ U)
    linarith
  have h₂ : 3 ≤ exp (2*L) := by linarith [add_one_le_exp (2*L)]
  calc
    _ ≤ 1+exp L*(2*exp L) := by gcongr
    _ = 1+2*exp (2*L) := by rw [two_mul L,exp_add]; ring
    _ ≤ 3*exp (2*L) := by linarith
    _ ≤ exp (2*L)*exp (2*L) := mul_le_mul_of_nonneg_right h₂ (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem piece_cost (h : 8 ≤ B) (hl : boost*B ≤ L) :
    (exp (2*B))^(Guard.A0+2) ≤ exp L := by
  rw [← exp_nat_mul,Nat.cast_add,Nat.cast_ofNat,exp_le_exp]
  linarith only [boost_ge' (show 0 ≤ B by linarith),h,hl]

theorem codes_cost (h : 8 ≤ B) (hl : boost*B ≤ L) :
    codeSize (exp (2*B)) L (slots B) ≤ exp (5*(slots B:ℝ)*L) := by
  have hl' : 1 ≤ L := (one_le_mul_of_one_le_of_one_le boost_one (by linarith)).trans hl
  have he := (pow_le_boost (by linarith : 0 ≤ B)).trans (exp_le_exp.mpr hl)
  have ht := ticket_cost hl' (pow_nonneg (exp_pos _).le _) he
  apply (mul_le_mul (piece_cost h hl)
    (pow_le_pow_left₀ (by positivity) ht (slots B)) (by positivity) (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right (slot_one h) (show 0 ≤ L by linarith)]

theorem plans_cost (h : 8 ≤ B) (hn : (n:ℝ)+1 ≤ B) (hl : boost*B ≤ L) :
    (codeSize (exp (2*B)) L (slots B))^(n+1) ≤ exp (8*B*(slots B:ℝ)*L) := by
  have hl' : 1 ≤ L := (one_le_mul_of_one_le_of_one_le boost_one (by linarith)).trans hl
  apply (pow_le_pow_left₀ (by unfold codeSize; positivity) (codes_cost h hl) (n+1)).trans
  rw [← exp_nat_mul,exp_le_exp,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ B*(8*(slots B:ℝ)*L) := by gcongr; norm_num
    _ = _ := by ring

theorem tree_cost (h : 8 ≤ B) (hn : (n:ℝ)+1 ≤ B) (hl : boost*B ≤ L) :
    1+((n:ℝ)+1)*((slots B:ℝ)*L) ≤ 8*B*(slots B:ℝ)*L := by
  have hl' : 1 ≤ L := (one_le_mul_of_one_le_of_one_le boost_one (by linarith)).trans hl
  have he : 1 ≤ B*((slots B:ℝ)*L) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_mul_of_one_le_of_one_le (slot_one h) hl')
  have he' : 0 ≤ (slots B:ℝ)*L := by positivity
  linarith [mul_le_mul_of_nonneg_right hn he']

end Budget
end Scales.Double.Records
