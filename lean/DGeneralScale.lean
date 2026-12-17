import DGeneralAlphabet

/-! Accuracy losses for the variational, rounding and common
approximation steps, with a single base for their numerical budgets. -/

noncomputable section
namespace Scales.Double.General
open Scales.Upper Scales.Upper.CubeDefs Finset Real
open scoped BigOperators Classical

variable {p s a R C : ℕ} {δ K ε X : ℝ}
local notation "F" => ZMod p

def eta (K ε : ℝ) := ε/(16*K)
def mult (s : ℕ) (K ε : ℝ) := CubeBridge.multiplier s (2*eta K ε)
def precision (s : ℕ) (K ε : ℝ) := eta K ε / (4*2^s*mult s K ε)
def sizeBase (s R : ℕ) (K ε : ℝ) := (R:ℝ)*(2*K/ε)^(2^s:ℕ)

structure Setting (s R : ℕ) (K ε : ℝ) : Prop where
  order : 2 ≤ s
  count : 1 ≤ R
  scale : 1 ≤ K
  pos : 0 < ε
  small : ε ≤ 1/2

namespace Setting

variable (h : Setting s R K ε)
include h

theorem scale_pos : 0 < K := by linarith [h.scale]

theorem eta_pos : 0 < eta K ε := div_pos h.pos (by linarith [h.scale])
theorem eta_small : eta K ε ≤ 1/4 := by
  apply (div_le_iff₀ (by linarith [h.scale] : 0 < 16*K)).mpr
  linarith [h.small,h.scale]

omit h in
theorem mult_eq : mult s K ε = (2/eta K ε)^(2^s:ℕ) := by
  unfold mult CubeBridge.multiplier
  rw [show 2*eta K ε/2 = eta K ε by ring]

theorem mult_one : 1 ≤ mult s K ε := by
  rw [mult_eq]
  exact one_le_pow₀ ((le_div_iff₀ h.eta_pos).mpr (by linarith [h.eta_small]))

theorem mult_pos : 0 < mult s K ε := zero_lt_one.trans_le h.mult_one

theorem prec_pos : 0 < precision s K ε :=
  div_pos h.eta_pos (mul_pos (by positivity) h.mult_pos)

theorem prec_small : precision s K ε ≤ 1/4 := by
  have hm : 1 ≤ 4*(2:ℝ)^s*mult s K ε :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by norm_num))) h.mult_one
  exact (div_le_self h.eta_pos.le hm).trans h.eta_small

theorem prec_error :
    mult s K ε * ((2:ℝ)^s * precision s K ε + 2 * precision s K ε) ≤ eta K ε := by
  have h₁ : 1 ≤ (2:ℝ)^s := one_le_pow₀ (by norm_num)
  have hm := h.mult_pos
  have hd := h.prec_pos
  calc
    _ ≤ mult s K ε * (4 * 2^s * precision s K ε) := by
      apply mul_le_mul_of_nonneg_left _ hm.le
      linarith [mul_le_mul_of_nonneg_right h₁ hd.le]
    _ = _ := by unfold precision; field_simp

theorem rate : 4 ≤ 2*K/ε := (le_div_iff₀ h.pos).mpr (by linarith [h.scale,h.small])

theorem raw_le : (2*K/ε)^(2^s:ℕ) ≤ sizeBase s R K ε :=
  le_mul_of_one_le_left (pow_nonneg (by linarith [h.rate]) _) (by exact_mod_cast h.count)

theorem factor_le : 2*K/ε ≤ sizeBase s R K ε :=
  (le_self_pow₀ (by linarith [h.rate] : 1 ≤ 2*K/ε) (by positivity)).trans h.raw_le

theorem base_four : 4 ≤ sizeBase s R K ε := h.rate.trans h.factor_le

theorem base_one : 1 ≤ sizeBase s R K ε := by linarith [h.base_four]

theorem count_le : (R:ℝ) ≤ sizeBase s R K ε :=
  le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [h.rate]))

theorem vertices : (2:ℝ)^s ≤ sizeBase s R K ε := by
  apply le_trans _ h.raw_le
  apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith [h.rate] : 2 ≤ 2*K/ε) s).trans
  exact pow_le_pow_right₀ (by linarith [h.rate]) (Nat.lt_two_pow_self.le)

theorem multiplier : mult s K ε ≤ sizeBase s R K ε ^ 3 := by
  have hr := h.rate
  have ha : 2/eta K ε ≤ (2*K/ε)^3 := by
    rw [show 2/eta K ε = 16*(2*K/ε) by unfold eta; rw [div_div_eq_mul_div]; ring,pow_succ]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (16:ℝ) ≤ 4^2).trans (pow_le_pow_left₀ (by norm_num) hr _)) (by linarith)
  rw [mult_eq]
  apply (pow_le_pow_left₀ (div_nonneg (by norm_num) h.eta_pos.le) ha _).trans
  rw [← pow_mul,Nat.mul_comm 3,pow_mul]
  exact pow_le_pow_left₀ (by have := h.scale_pos; have := h.pos; positivity) h.raw_le _

end Setting
end Scales.Double.General
