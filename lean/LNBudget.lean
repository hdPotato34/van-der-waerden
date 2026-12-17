import LNSize

/-! The powers entering the two factors in the log word bound. -/
namespace Scales.Convolution.Num
open Real

def countExp (u t : ℕ) := 16^(t+3) * v u t * (w u + 1)^(t+1)

variable {u t k : ℕ}

theorem power_budget (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) :
    countExp u t * 2^(64*u^6) ≤ 2^E u := by
  have hx : (w u+1)^(t+1) ≤ 2^(120*u^5) := by
    refine (Nat.pow_le_pow_left (w_bound hu) _).trans ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have h' : t+1 ≤ 3*u^4 := by have := upow hu 4; omega
    exact (Nat.mul_le_mul_left (40*u) h').trans (le_of_eq (by ring))
  have hr : 65536*u^6 ≤ u^7 := ratio hu 6
  have h4 := monoPow hu (by decide : 4 ≤ 6)
  have h5 := monoPow hu (by decide : 5 ≤ 6)
  have h6 := upow hu 6
  have h7 := monoPow hu (by decide : 7 ≤ 8)
  unfold countExp E
  refine (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.mul_le_mul_left (16^(t+3)) (v_bound hu ht)) hx)).trans ?_
  rw [show (16:ℕ) = 2^4 by decide, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem base_exp (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) :
    2 + 6*(u+3)^8 * (100*b u t ^ 2) * H u t ≤ 2^(64*u^6) := by
  have hu6 : u ≤ u^6 := Nat.le_self_pow (by decide) _
  have h6 := upow hu 6
  have hc : 6*(u+3)^8 ≤ 2^(16*u) := by
    refine (Nat.mul_le_mul (by decide : 6 ≤ 2^3)
      (Nat.pow_le_pow_left (show u+3 ≤ 2^(u+2) from Nat.lt_two_pow_self) _)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hw : 100*b u t ^ 2 ≤ 2^(20*u^6) := by
    have h := (width_log hu ht).2
    unfold b
    refine (Nat.mul_le_mul_right _ (by decide : 100 ≤ 2^7)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hh : 6*(u+3)^8 * (100*b u t ^ 2) * H u t ≤ 2^(60*u^6) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul hc hw) (H_bound hu ht)).trans ?_
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ≤ 2^(60*u^6) := Nat.le_self_pow (by omega) _
  refine (Nat.add_le_add h2 hh).trans ?_
  rw [← two_mul, ← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem base_positive (u t : ℕ) : 0 < (4:ℕ)*B u t^H u t :=
  Nat.mul_pos (by decide) (pow_pos (B_pos _ _) _)

theorem base_log (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) :
    log (↑(4*B u t^H u t:ℕ):ℝ) ≤ (2:ℝ)^(64*u^6) := by
  have he : 4*B u t ^ H u t = 2^(2 + 6*(u+3)^8 * (100*b u t ^ 2) * H u t) := by
    unfold B K
    rw [pow_add, ← pow_mul, ← pow_mul, ← Nat.mul_assoc (6*(u+3)^8)]
    rfl
  rw [he, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have hlog : log 2 ≤ (1:ℝ) := by
    have := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  refine (mul_le_of_le_one_right (by positivity) hlog).trans ?_
  exact_mod_cast base_exp hu ht

theorem max_base (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) :
    K (u+1) ≤ B u t ^ H u t ∧ v u t ≤ B u t ^ H u t ∧ 2 ≤ B u t ^ H u t := by
  have hH : 0 < H u t := by unfold H; omega
  have hk := (B_ge hu ht).trans (Nat.le_self_pow hH.ne' _)
  refine ⟨hk, (v_small hu ht).trans ((K_mono (Nat.le_succ _)).trans hk), ?_⟩
  exact le_trans (Nat.le_self_pow (by positivity) _) hk

end Scales.Convolution.Num
