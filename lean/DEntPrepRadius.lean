import DEntPrepScale

/-! Recursive cost of recording. -/

noncomputable section
namespace Scales.Double.Records
open Finset Scales.Upper Real
open scoped Classical BigOperators

namespace Budget

variable {n H : ℕ} {U L B D : ℝ}

theorem slot_bound (h : 8 ≤ B) : (slots B:ℝ) ≤ B^213 := by
  have hb : 2 ≤ B := by linarith
  have hb1 : 1 ≤ B := by linarith
  have hn : 0 ≤ B := by linarith
  have h₁ : 2^200 * (4*B)^4 ≤ B^212 := by
    calc
      _ ≤ B^200*((B^2)*B)^4 := by
        have hh := pow_le_pow_left₀ (by norm_num) hb 2
        norm_num at hh
        gcongr
      _ = _ := by rw [← pow_succ,← pow_mul,← pow_add]
  have h₂ : (slots B:ℝ) ≤ 2^200 * (4*B)^4+1 := (Nat.ceil_lt_add_one (by positivity)).le
  apply h₂.trans
  calc
    _ ≤ B^212+B^212 := add_le_add h₁ (one_le_pow₀ hb1)
    _ ≤ _ := by rw [← two_mul,pow_succ' B 212]; exact mul_le_mul_of_nonneg_right hb (by positivity)

def size (n : ℕ) (B : ℝ) := (boost^n*B)^(256*(n+1))

theorem base_le (n : ℕ) (h : 1 ≤ B) : B ≤ boost^n*B :=
  le_mul_of_one_le_left (by linarith) (one_le_pow₀ boost_one)

theorem size_ge (n : ℕ) (h : 1 ≤ B) : B ≤ size n B := by
  have hb := base_le n h
  exact hb.trans (le_self_pow₀ (h.trans hb) (by omega))

theorem size_succ (n : ℕ) (B : ℝ) :
    size (n+1) B = (boost^(n+1)*B)^256 * size n (boost*B) := by
  unfold size
  rw [show 256*(n+1+1) = 256+256*(n+1) by omega,pow_add,pow_succ boost n,mul_assoc]

theorem factor (n : ℕ) (h : 8 ≤ B) :
    8*B*(slots B:ℝ) ≤ (boost^(n+1)*B)^256 := by
  have h₁ : 1 ≤ B := by linarith
  have h₂ : 0 ≤ B := by linarith
  calc
    _ ≤ B*B*B^213 := mul_le_mul (mul_le_mul_of_nonneg_right h h₂) (slot_bound h)
        (Nat.cast_nonneg _) (by positivity)
    _ = B^215 := by rw [← sq,← pow_add]
    _ ≤ _ := (pow_le_pow_right₀ h₁ (show 215 ≤ 256 by decide)).trans
      (pow_le_pow_left₀ h₂ (base_le _ h₁) _)

theorem size_step (n : ℕ) (h : 8 ≤ B) :
    8*B*(slots B:ℝ)*size n (boost*B) ≤ size (n+1) B := by
  rw [size_succ]
  apply mul_le_mul_of_nonneg_right (factor _ h)
  have h' : 0 ≤ boost := le_trans zero_le_one boost_one
  have h'' : 0 ≤ B := by linarith
  unfold size
  positivity

theorem size_zero (h : 8 ≤ B) : 2*B ≤ size 0 B := by
  have h' : 1 ≤ B := by linarith
  simp only [size,pow_zero,one_mul,zero_add,mul_one]
  have h₂ : 2*B ≤ B^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  exact h₂.trans (pow_le_pow_right₀ h' (by decide))

end Budget
end Scales.Double.Records
