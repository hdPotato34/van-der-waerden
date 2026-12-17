import DTransport
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Simultaneous record, height and phase budget at the start of §4. -/

noncomputable section
namespace Scales.Double.Transport
open Real

def budget (ρ J B : ℕ) (L : ℝ) : ℝ :=
  100*(1+(ρ:ℝ))^2*(L+1+J*log (2*B))

variable {ρ J B : ℕ} {L : ℝ}

theorem budget_bounds (hB : 1 ≤ B) (hL : 0 ≤ L) :
    (3:ℝ)^J * (2*(B:ℝ)^J+1)^(ρ^2) ≤ exp (budget ρ J B L) ∧
    exp L * (3*(B:ℝ)^2)^J ≤ exp (budget ρ J B L) ∧
    exp L * (B:ℝ)^J ≤ exp (budget ρ J B L) := by
  have hb : 1 ≤ (B:ℝ) := by exact_mod_cast hB
  have hb0 : 0 < (B:ℝ) := zero_lt_one.trans_le hb
  let z := (J:ℝ)*log (2*B)
  have hz : 0 ≤ z := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith))
  have ht : (2*(B:ℝ))^J = exp z := by
    unfold z
    rw [exp_nat_mul, exp_log (by positivity)]
  have hoff : (3:ℝ)^J ≤ exp (3*z) := by
    rw [show (3:ℝ) = (↑(3:ℕ) : ℝ) by norm_num, exp_nat_mul, ← ht, pow_right_comm]
    exact pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num : (3:ℝ) ≤ 2^3)
        (pow_le_pow_left₀ (by norm_num) (by linarith) 3)) _
  have h3 : 2*(B:ℝ)^J+1 ≤ exp (2+z) := by
    rw [exp_add, ← ht]
    have h := pow_le_pow_left₀ hb0.le (by linarith : (B:ℝ) ≤ 2*B) J
    nlinarith [one_le_pow₀ (n := J) hb,
      mul_le_mul_of_nonneg_right (add_one_le_exp 2) (pow_nonneg (by positivity : (0:ℝ) ≤ 2*B) J)]
  have haux : (3*(B:ℝ)^2)^J ≤ exp (2*z) := by
    rw [show (2:ℝ) = (↑(2:ℕ) : ℝ) by norm_num, exp_nat_mul, ← ht, pow_right_comm]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hbud :
      3*z + (ρ:ℝ)^2*(2+z) ≤ budget ρ J B L ∧ L+2*z ≤ budget ρ J B L := by
    change _ ≤ 100*(1+(ρ:ℝ))^2*(L+1+z) ∧ _ ≤ 100*(1+(ρ:ℝ))^2*(L+1+z)
    constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) ρ) hL,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) ρ) hz,
      mul_nonneg (sq_nonneg (ρ:ℝ)) hL, mul_nonneg (sq_nonneg (ρ:ℝ)) hz,
      sq_nonneg (ρ:ℝ), Nat.cast_nonneg (α:=ℝ) ρ]
  have ha : exp L * (3*(B:ℝ)^2)^J ≤ exp (budget ρ J B L) := by
    apply le_trans (mul_le_mul_of_nonneg_left haux (exp_pos L).le)
    rw [← exp_add,exp_le_exp]
    exact hbud.2
  refine ⟨?_, ha, le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hb0.le (by nlinarith : (B:ℝ) ≤ 3*(B:ℝ)^2) J) (exp_pos L).le) ha⟩
  apply le_trans (mul_le_mul hoff (pow_le_pow_left₀ (by positivity) h3 _) (by positivity)
    (exp_pos _).le)
  rw [← exp_nat_mul, ← exp_add, exp_le_exp, Nat.cast_pow]
  exact hbud.1

theorem card_records_budget {X I : Type} [AddCommGroup X] [Fintype I]
    (d : ℕ → Fin 3 → X) (hρ : Fintype.card I ≤ ρ) (hB : 1 ≤ B) (hL : 0 ≤ L) :
    ((records I d J B).card : ℝ) ≤ exp (budget ρ J B L) := by
  have hc := (card_records I d J B).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left hρ 2)))
  apply le_trans _ (budget_bounds hB hL).1
  exact_mod_cast hc

#print axioms budget_bounds
#print axioms card_records_budget

end Scales.Double.Transport
