import DScheduleFrame
import DOrderBox

/-! Instantiate all sizes by powers of M. The exponent index increases
additively under composition. -/
noncomputable section
namespace Scales.Double.Schedule
open Scales.Upper Real Finset Transport Transport.Walk Transfer
open scoped BigOperators Classical

open Delete
namespace Parameters
variable {n p k H i s b r : ℕ} {a M α : ℝ}

def scale (j n : ℕ) (a : ℝ) := a^((n+2)^j)
def length (n : ℕ) (a : ℝ) := 16 * log (scale 18 n a)

theorem compose (n j t : ℕ) (a : ℝ) :
    scale j n a ^ ((n+2)^t) = scale (j+t) n a := by
  unfold scale
  rw [← pow_mul,← pow_add]

theorem grow (j t : ℕ) (ha : 1 ≤ a) {i : ℕ} (hi : i ≤ (n+2)^t) :
    scale j n a ^ i ≤ scale (j+t) n a := by
  rw [← compose]
  exact pow_le_pow_right₀ (one_le_pow₀ ha) hi

theorem below (j n : ℕ) (ha : 1 ≤ a) : a ≤ scale j n a :=
  le_self_pow₀ ha (by positivity)

theorem log_scale (j n : ℕ) (a : ℝ) :
    log (scale j n a) = ((n:ℝ)+2)^j * log a := by
  simp only [scale,log_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]

structure Base (n : ℕ) (a : ℝ) : Prop where
  large : 10000 ≤ a
  axes : (n:ℝ)+8 ≤ a
  room : (2:ℝ)^((n+2)^14) ≤ a
  power : 64*((n:ℝ)+2)^18 ≤ log a

theorem log2 : (1:ℝ)/2 ≤ log 2 := by
  linarith [one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]

lemma base_power (n : ℕ) (hM : 2 ≤ M) :
    64*((n:ℝ)+2)^18 ≤ log (scale 25 n M) := by
  rw [log_scale]
  have hn : (2:ℝ) ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h0 : 1 ≤ (n:ℝ)+2 := by linarith
  have h1 : 128 ≤ ((n:ℝ)+2)^7 := by
    exact le_trans (by norm_num : (128:ℝ) ≤ 2^7)
      ((pow_le_pow_left₀ (by norm_num) hn _).trans
      (pow_le_pow_right₀ h0 (by decide)))
  have h2 : (1:ℝ)/2 ≤ log M := log2.trans (log_le_log (by norm_num) hM)
  calc
    _ = 128*((n:ℝ)+2)^18*(1/2) := by ring
    _ ≤ ((n:ℝ)+2)^7*((n:ℝ)+2)^18*log M :=
      mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (by norm_num) (by positivity)
    _ = _ := by rw [← pow_add]

theorem base (n : ℕ) (hM : 2 ≤ M) : Base n (scale 25 n M) := by
  have h0 : 1 ≤ M := by linarith
  have h1 : 14 ≤ (n+2)^25 := by
    exact le_trans (by decide : 14 ≤ 2^4)
      ((Nat.pow_le_pow_left (by omega : 2 ≤ n+2) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos (n+1)) (by decide)))
  have h2 : 10000 ≤ scale 25 n M :=
    (le_trans (by norm_num : (10000:ℝ) ≤ 2^14)
      ((pow_le_pow_left₀ (by norm_num) hM _).trans (pow_le_pow_right₀ h0 h1)))
  have h3 : n+8 ≤ (n+2)^25 := by
    have hh : 8 ≤ (n+2)^3 :=
      le_trans (by decide : 8 ≤ 2^3) (Nat.pow_le_pow_left (by omega) _)
    calc
      _ ≤ 8*(n+2) := by omega
      _ ≤ (n+2)^3*(n+2) := Nat.mul_le_mul_right _ hh
      _ ≤ _ := by rw [← pow_succ];exact Nat.pow_le_pow_right (by omega) (by decide)
  have h5 : (n:ℝ)+8 ≤ scale 25 n M := by
    exact le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=n+8)).le :
      (n:ℝ)+8 ≤ (2:ℝ)^(n+8))
      ((pow_le_pow_left₀ (by norm_num) hM _).trans (pow_le_pow_right₀ h0 h3))
  refine ⟨h2,h5,?_,base_power n hM⟩
  exact (pow_le_pow_left₀ (by norm_num) hM _).trans
    (pow_le_pow_right₀ h0 (Nat.pow_le_pow_right (by omega) (by decide : (14:ℕ) ≤ 25)))


theorem Base.one (h : Base n a) : 1 ≤ a := by linarith only [h.large]
theorem Base.pos (h : Base n a) : 0 < a := zero_lt_one.trans_le h.one
theorem Base.log_one (h : Base n a) : 1 ≤ log a := by
  have hl : 4 ≤ a := by linarith only [h.large]
  have he := log_le_log (by norm_num : (0:ℝ)<2*2) (by linarith : 2*2 ≤ a)
  rw [log_mul (by norm_num) (by norm_num)] at he
  linarith only [log2,he]

lemma control_log {x : ℝ} (ha : 0 < a) (hx : 64*x ≤ log a) (hl : 0 ≤ log a) :
    16*(x * log a) ≤ a := by
  have he : (log a)/2 ≤ exp ((log a)/2) := by linarith [add_one_le_exp (log a/2)]
  have h := mul_self_le_mul_self (by positivity) he
  rw [← exp_add,add_halves,exp_log ha] at h
  linarith only [h,mul_le_mul_of_nonneg_right hx hl]

theorem length_upper (h : Base n a) : length n a ≤ a := by
  rw [length,log_scale]
  exact control_log h.pos h.power (log_nonneg h.one)

lemma length_lower (h : Base n a) :
    1000*((n:ℝ)+1)*(1+log a) ≤ length n a := by
  rw [length,log_scale]
  have hh : 128 ≤ ((n:ℝ)+2)^17 := by
    have hi : 2 ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact le_trans (by norm_num : (128:ℝ) ≤ 2^7)
      ((pow_le_pow_left₀ (by norm_num) hi _).trans
      (pow_le_pow_right₀ (by linarith) (by decide)))
  have hl := h.log_one
  have hv : 128*((n:ℝ)+1) ≤ ((n:ℝ)+2)^18 := by
    rw [pow_succ]
    exact mul_le_mul hh (by linarith) (by positivity) (by positivity)
  calc
    _ ≤ 1000*((n:ℝ)+1)*(2*log a) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 16*(128*((n:ℝ)+1)*log a) := by
      nlinarith only [show 0 ≤ ((n:ℝ)+1)*log a from mul_nonneg (by positivity) (by linarith)]
    _ ≤ _ := by gcongr

end Parameters
end Scales.Double.Schedule
