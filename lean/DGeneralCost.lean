import DGeneralScale

/-! A single rounded product alphabet and the common approximation
precision fit inside the claimed power. -/

noncomputable section
namespace Scales.Double.General
open Scales.Upper Scales.Upper.CubeDefs Finset Real
open scoped BigOperators Classical

variable {p s a R C : ℕ} {δ K ε X : ℝ}
local notation "F" => ZMod p

namespace Setting
variable (h : Setting s R K ε)
include h

theorem eta_recip : 1/eta K ε ≤ sizeBase s R K ε ^ 3 := by
  have h₁ : 8 ≤ sizeBase s R K ε ^ 2 := by
    exact (by norm_num : (8:ℝ) ≤ 4^2).trans (pow_le_pow_left₀ (by norm_num) h.base_four _)
  rw [show 1/eta K ε = 8*(2*K/ε) by unfold eta; rw [div_div_eq_mul_div]; ring,pow_succ]
  exact mul_le_mul h₁ h.factor_le (by linarith [h.rate]) (sq_nonneg _)

theorem prec_recip : 1/precision s K ε ≤ sizeBase s R K ε ^ 8 := by
  let x := sizeBase s R K ε
  have hx : 0 < x := by unfold x; linarith [h.base_four]
  calc
    _ = 4*(2:ℝ)^s*mult s K ε*(1/eta K ε) := by unfold precision; rw [one_div,inv_div]; ring
    _ ≤ x*x*x^3*x^3 := by
      have hn := h.eta_pos
      have hm := h.mult_pos
      exact mul_le_mul (mul_le_mul
        (mul_le_mul h.base_four h.vertices (by positivity) hx.le)
        h.multiplier hm.le (by positivity)) h.eta_recip (by positivity) (by positivity)
    _ = _ := by change _ = x^8; ring

theorem order_le : (s:ℝ) ≤ sizeBase s R K ε :=
  (by exact_mod_cast (Nat.lt_two_pow_self (n:=s)).le : (s:ℝ) ≤ 2^s).trans h.vertices

theorem output_count : (2:ℝ)*R ≤ sizeBase s R K ε ^ 2 := by
  rw [sq]
  exact mul_le_mul (by linarith [h.base_four]) h.count_le (Nat.cast_nonneg _) (by linarith [h.base_one])

theorem alphabet {a : ℕ} (ha : (a:ℝ) = 2*R) :
    (∑ _i : Fin s, log (Fintype.card (Alphabet s a (precision s K ε)))) ≤
      sizeBase s R K ε ^ 16 := by
  let x := sizeBase s R K ε
  have hx : 4 ≤ x := h.base_four
  have h₁ : 1 ≤ x := by linarith
  have hd := h.prec_pos
  have hlog : log (8/precision s K ε) ≤ x^10 := by
    apply (log_le_sub_one_of_pos (by positivity)).trans
    apply (sub_le_self _ zero_le_one).trans
    rw [div_eq_mul_one_div]
    apply (mul_le_mul ((by norm_num : (8:ℝ) ≤ 4^2).trans
      (pow_le_pow_left₀ (by norm_num) hx _)) h.prec_recip (by positivity) (by positivity)).trans
    change x^2*x^8 ≤ x^10
    rw [← pow_add]
  have hlog' : 0 ≤ log (8/precision s K ε) :=
    log_nonneg ((one_le_div hd).mpr (by linarith [h.prec_small]))
  apply (alphabet_bound s a hd h.prec_small).trans
  rw [ha]
  calc
    _ ≤ x*(x*(x^2*x^10)) := by
      have h₂ := h.order_le
      have h₃ := h.vertices
      have h₄ := h.output_count
      gcongr
    _ = x^14 := by ring
    _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)

theorem base_cost {a : ℕ} (ha : (a:ℝ) = 2*R) :
    (2+sizeBase s R K ε^16+a)/precision s K ε ≤ sizeBase s R K ε^25 := by
  let x := sizeBase s R K ε
  have hx : 4 ≤ x := h.base_four
  have h₁ : 1 ≤ x := by linarith
  have ha' : (a:ℝ) ≤ x^16 := ha.le.trans (h.output_count.trans (pow_le_pow_right₀ h₁ (by decide)))
  have ht : 2 ≤ x^16 := (by linarith : 2 ≤ x).trans (le_self_pow₀ h₁ (by decide))
  have h' : 2+x^16+a ≤ x^17 := by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hx (pow_nonneg (by linarith : 0 ≤ x) 16)]
  rw [div_eq_mul_one_div]
  apply (mul_le_mul h' h.prec_recip (one_div_nonneg.mpr h.prec_pos.le) (by positivity)).trans
  change x^17*x^8 ≤ x^25
  rw [← pow_add]

theorem power (C : ℕ) {a : ℕ} (ha : (a:ℝ) = 2*R) :
    ((2+sizeBase s R K ε^16+a)/precision s K ε)^((s+2)^(C+16)) ≤
      sizeBase s R K ε^((s+2)^(C+19)) := by
  have hx := h.base_one
  have hd := h.prec_pos
  apply (pow_le_pow_left₀ (by positivity) (h.base_cost ha) _).trans
  rw [← pow_mul]
  apply pow_le_pow_right₀ hx
  rw [show C+19 = 3+(C+16) by omega,pow_add (s+2) 3]
  exact Nat.mul_le_mul_right _ ((by decide : 25 ≤ 4^3).trans
    (Nat.pow_le_pow_left (by have := h.order; omega) _))

end Setting
end Scales.Double.General
