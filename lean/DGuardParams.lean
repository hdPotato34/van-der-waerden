import DGuardRegular

/-! Dyadic bookkeeping for the short guard lists. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper LocalAffine BohrGeometry Finset
open scoped Classical BigOperators

def width (H : ℕ) : ℝ := 1/(2:ℝ)^(256*H)
def radius (H : ℕ) : ℝ := 1/(2:ℝ)^(513*H)
def length (H : ℕ) := 2^120 * H^4

theorem power_size (H : ℕ) (hh : 1 ≤ H) : length H ≤ 2^(124*H) := by
  have hu : H ≤ 2^H := (Nat.lt_two_pow_self).le
  unfold length
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 4))
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem dyadic_growth (H : ℕ) (hh : 1 ≤ H) {d : ℕ} (hd : d ≤ length H) :
    ((2^(256*H+1):ℕ):ℝ)^d < (8/7:ℝ)^(2^(256*H):ℕ) := by
  have hu : H ≤ 2^H := (Nat.lt_two_pow_self).le
  have hs : 8 * (256*H+1) ≤ 2^(12+H) := by
    rw [pow_add]
    change 8 * (256*H+1) ≤ 4096 * 2^H
    omega
  have hn : 8*((256*H+1)*d) < 2^(256*H) := by
    rw [← mul_assoc]
    apply lt_of_le_of_lt (Nat.mul_le_mul hs (hd.trans (power_size H hh)))
    rw [← pow_add]
    exact pow_lt_pow_right₀ (by decide) (by omega)
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  apply lt_of_le_of_lt (pow_le_pow_left₀ (by norm_num)
    (show (2:ℝ) ≤ (8/7)^8 by norm_num) _)
  rw [← pow_mul]
  exact pow_lt_pow_right₀ (by norm_num) hn

theorem short_overlap {p H : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hh : 1 ≤ H) (hd : S.card ≤ length H) :
    ∃ B ⊆ ball S (width H), Overlap B (ball S (radius H)) := by
  refine regular (by unfold width; positivity) (by unfold radius; positivity)
    (by positivity) ?_ (dyadic_growth H hh hd) ?_
  · unfold width
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    field_simp
    exact le_rfl
  · unfold width radius
    rw [Nat.cast_pow,Nat.cast_ofNat,mul_one_div,div_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      ← pow_succ,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem width_small {H d : ℕ} (hh : 1 ≤ H) (hd : d ≤ length H) :
    2 * width H ≤ 1 / ((2:ℝ)^(8*H+100) * (1+d)) := by
  have hu : (d:ℝ) ≤ 2^(124*H) := by exact_mod_cast hd.trans (power_size H hh)
  have h1 : (1:ℝ)+d ≤ 2^(124*H+1) := by
    rw [pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 124*H)]
  unfold width
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity))
  rw [← pow_add,← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Scales.Double.Guard
