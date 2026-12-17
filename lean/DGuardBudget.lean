import DGuardMask
import DGuardShort

/-! The U-parameter version of Corollary 3. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper MaskRows Real

def A0 : ℕ := 1000000000

theorem level_lower {β : ℝ} {H : ℕ} (hβ : 0 < β) (hh : 1 ≤ H)
    (he : 2/β ≤ (2:ℝ)^H) : radius H ≤ level β H := by
  have hl : 2/(2:ℝ)^H ≤ β := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hβ).mp he
  calc
    _ ≤ 1/(2:ℝ)^(H+(8*H+100)+1) := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
    _ = (2/(2:ℝ)^H)/(2:ℝ)^(8*H+100)/4 := by rw [pow_succ,pow_add]; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hl (by positivity)) (by norm_num)

theorem mask_scale {U : ℝ} (hu : 8 ≤ U) : 1/b U ≤ U^(3*15000) := by
  have h0 : 0 < U := by linarith only [hu]
  rw [b,← inv_eq_one_div,← inv_pow,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [inv_div,div_eq_mul_inv,mul_inv,inv_div,inv_div,div_one,div_one]
  calc
    _ = 4*U^2 := by ring
    _ ≤ U*U^2 := mul_le_mul_of_nonneg_right (by linarith only [hu]) (sq_nonneg _)
    _ = _ := by ring

theorem inverse_power {U B : ℝ} (hu : 8 ≤ U) (hb : 0 < B) (hm : 1/B ≤ U^(3*15000))
    (k : ℕ) : 8/B^k ≤ U^((3*15000)*k+1) := by
  rw [div_eq_mul_one_div,← one_pow k,← div_pow,pow_succ',pow_mul]
  exact mul_le_mul hu (pow_le_pow_left₀ (by positivity) hm _) (by positivity) (by linarith only [hu])

theorem parameters {U B : ℝ} (hu : 8 ≤ U) (hb : 0 < B) (hm : 1/B ≤ U^(3*15000)) :
    1/U^A0 ≤ B^17/8 ∧
    ∃ H : ℕ, 1 ≤ H ∧ 2/(B^16/4) ≤ (2:ℝ)^H ∧
      1/U^A0 ≤ radius H ∧ 1/U^A0 ≤ level (B^16/4) H ∧
      (length H : ℝ) ≤ 2^200 * (log U / log 2)^4 := by
  have h0 : 0 < U := by linarith only [hu]
  have h1 : 1 ≤ U := by linarith only [hu]
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hl : log 2 ≤ log U := log_le_log (by norm_num) (by linarith only [hu])
  let L := log U / log 2
  have hl' : 1 ≤ L := (one_le_div h2).mpr hl
  let H := ⌈720001*L⌉₊
  have hc : 720001*L ≤ H := Nat.le_ceil _
  have hc' : (H:ℝ) < 720001*L+1 := Nat.ceil_lt_add_one (by linarith only [hl'])
  have hh : 1 ≤ H := by exact_mod_cast (show (1:ℝ) ≤ H by linarith only [hc,hl'])
  have hu' : (H:ℝ) ≤ 2^20*L := by linarith only [hc',hl']
  have hlo : 720001*log U ≤ H*log 2 := by
    unfold L at hc
    rw [← mul_div_assoc] at hc
    exact (div_le_iff₀ h2).mp hc
  have hhi : (H:ℝ)*log 2 ≤ 2^20*log U := by
    unfold L at hu'
    rw [← mul_div_assoc] at hu'
    exact (le_div_iff₀ h2).mp hu'
  have he : 2/(B^16/4) ≤ (2:ℝ)^H := by
    rw [div_div_eq_mul_div,show (2:ℝ)*4 = 8 by norm_num]
    apply (inverse_power hu hb hm 16).trans
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_pow]
    norm_num
    exact hlo
  have hr : 1/U^A0 ≤ radius H := by
    apply one_div_le_one_div_of_le (by positivity)
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_pow,A0]
    push_cast
    linarith
  refine ⟨?_,H,hh,he,hr,hr.trans (level_lower (by positivity) hh he),?_⟩
  · have ht := (inverse_power hu hb hm 17).trans
      (pow_le_pow_right₀ h1 (show (3*15000)*17+1 ≤ A0 by decide))
    simpa only [one_div,inv_div] using one_div_le_one_div_of_le (by positivity) ht
  · unfold length
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu' 4)
      (by positivity : (0:ℝ) ≤ 2^120)).trans_eq ?_
    unfold L
    ring

end Scales.Double.Guard
