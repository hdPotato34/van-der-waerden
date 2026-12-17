import LNLogCost

/-! The lower end of the prime interval gives the claimed double logarithm. -/
namespace Scales.Convolution.Num
open Real

variable {u t p : ℕ}

theorem log_two_half : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

theorem log_big_base (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) :
    2 ≤ log (B u t : ℝ) := by
  have h : 2^4 ≤ B u t := by
    have he : 1 ≤ (u+1)^8 := pow_pos (show 0 < u+1 by omega) 8
    exact (Nat.pow_le_pow_right (by decide) (show 4 ≤ 6*(u+1)^8 by omega)).trans
      (B_ge hu ht)
  have hr := log_le_log (show (0:ℝ) < 2^4 by norm_num)
    (show (2:ℝ)^4 ≤ B u t by exact_mod_cast h)
  rw [log_pow] at hr
  norm_num at hr
  linarith [log_two_half]

theorem Q_pow (u t : ℕ) :
    Q u t ^ (b u t ^ n u) = B u t ^ ((b u t ^ n u)^(t+1)) := by
  unfold Q
  rw [pow_succ (b u t ^ n u) t, pow_mul]

theorem log_prime (hu : 65536 ≤ u) (ht : t ≤ 2*u^4)
    (hp : Q u t ^ (b u t ^ n u) ≤ 2*p) :
    ((b u t : ℝ)^(n u))^(t+1) ≤ log (p:ℝ) := by
  rw [Q_pow] at hp
  let X := (b u t ^ n u)^(t+1)
  have hX : 0 < X := by unfold X b; positivity
  have hB := B_pos u t
  have hP : 0 < p := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (pow_pos hB _) hp)
  have hr := log_le_log
    (show (0:ℝ) < (B u t:ℝ)^X by positivity)
    (show (B u t:ℝ)^X ≤ 2 * (p:ℝ) by exact_mod_cast hp)
  rw [log_pow, log_mul (by norm_num) (by positivity)] at hr
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hh := mul_le_mul_of_nonneg_left (log_big_base hu ht) (Nat.cast_nonneg (α:=ℝ) X)
  have hx' : (X:ℝ) ≤ log (p:ℝ) := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  simpa only [X, Nat.cast_pow] using hx'

theorem real_width (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) :
    6*(u:ℝ)^8 - (t:ℝ)^2/2 - 2*(u:ℝ)^7 ≤ (widthLog u t:ℝ) * n u := by
  have hw := (width_bounds hu ht).2
  have h : (6:ℝ)*(u:ℝ)^8 ≤ (widthLog u t:ℝ)*n u +
      (↑(t^2/2 : ℕ) : ℝ) + 2*(u:ℝ)^7 := by exact_mod_cast hw
  have hh : (↑(t^2/2 : ℕ) : ℝ) * 2 ≤ (t:ℝ)^2 := by
    exact_mod_cast Nat.div_mul_le_self (t^2) 2
  linarith

theorem growth (hu : 65536 ≤ u) (ht : t ≤ 2*u^4)
    (hp : Q u t ^ (b u t ^ n u) ≤ 2*p) :
    log 2 * ((t:ℝ)+1) * (6*(u:ℝ)^8 - (t:ℝ)^2/2 - 2*(u:ℝ)^7) ≤
      log (log (p:ℝ)) := by
  have hb := b_lower hu ht
  have hl := log_le_log (by positivity) (log_prime hu ht hp)
  rw [log_pow, log_pow, b, Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_add,
    Nat.cast_one] at hl
  refine le_trans ?_ hl
  have hl2 : 0 ≤ log 2 := le_trans (by norm_num) log_two_half
  refine (mul_le_mul_of_nonneg_left (real_width hu ht) (by positivity)).trans ?_
  exact le_of_eq (by ring)

#print axioms log_cost
#print axioms log_cost_all
#print axioms growth

end Scales.Convolution.Num
