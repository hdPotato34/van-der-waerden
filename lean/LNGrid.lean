import LNPrime
import LNBinary

/-! Nested grid spacings with room for rounding a progression. -/
namespace Scales.Convolution.Num

def gridExp (u : ℕ) : ℕ := 8*u^12-5*u^11

def A (u : ℕ) : ℕ :=
  if u ≤ 65536 then 1 else 2^(2^(gridExp (u-1)))

variable {u v p : ℕ}

theorem A_pos (u : ℕ) : 0 < A u := by
  unfold A
  split <;> positivity

theorem A_start : A 65536 = 1 := by
  rw [A, ite_eq_left (le_refl _)]

theorem A_next (hu : 65536 ≤ u) :
    A (u+1) = 2^(2^(gridExp u)) := by
  rw [A, ite_eq_right (by omega), Nat.add_sub_cancel]

theorem gridExp_step (u : ℕ) :
    gridExp u + 1 ≤ gridExp (u+1) := by
  have h1 : 1 ≤ (u+1)^11 := pow_pos (show 0 < u+1 by omega) _
  have h2 : u^11 ≤ (u+1)^11 := Nat.pow_le_pow_left (by omega) _
  have he := Nat.mul_le_mul_left u h2
  unfold gridExp
  rw [show 8*(u+1)^12 = 8*(u+1)^11 + 8*(u*(u+1)^11) by ring,
    show 8*u^12 = 8*(u*u^11) by ring]
  omega

theorem gridExp_mono : Monotone gridExp :=
  monotone_nat_of_le_succ (fun i => le_trans (Nat.le_succ _) (gridExp_step i))

theorem A_dvd (h : u ≤ v) : A u ∣ A v := by
  unfold A
  by_cases hu : u ≤ 65536
  · rw [ite_eq_left hu]
    exact one_dvd _
  · rw [ite_eq_right hu, ite_eq_right (by omega)]
    apply pow_dvd_pow
    exact Nat.pow_le_pow_right (by decide) (gridExp_mono (Nat.sub_le_sub_right h _))

theorem A_mono : Monotone A :=
  fun _ _ h => Nat.le_of_dvd (A_pos _) (A_dvd h)

theorem gridExp_large (hu : 65536 ≤ u) :
    7+12*(u+3)^8 ≤ gridExp u := by
  have h8 : (u+3)^8 ≤ 256*u^8 :=
    (Nat.pow_le_pow_left (by omega : u+3 ≤ 2*u) 8).trans (le_of_eq (by ring))
  have hr : 65536*u^8 ≤ u^9 := ratio hu 8
  have h9 := monoPow hu (by decide : 9 ≤ 11)
  have h11 := monoPow hu (by decide : 11 ≤ 12)
  have h := upow hu 8
  unfold gridExp
  omega

theorem A_large (hu : 65536 ≤ u) :
    100*K (u+3)^2 ≤ A (u+1) := by
  rw [A_next hu,K]
  refine (Nat.mul_le_mul_right _ (by decide : 100 ≤ 2^7)).trans ?_
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [show 6*(u+3)^8*2 = 12*(u+3)^8 by ring]
  exact (gridExp_large hu).trans Nat.lt_two_pow_self.le

theorem A_ge (hu : 65536 ≤ u) : K (u+3) ≤ A (u+1) := by
  exact le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 100)).trans (A_large hu))

theorem A_step (hu : 65536 ≤ u) :
    2*K (u+3)*A (u+1) < A (u+2) := by
  have h : 2*K (u+3) < A (u+1) := by
    have he := Nat.le_self_pow (by decide : 2 ≠ 0) (K (u+3))
    have := K_pos (u+3)
    exact lt_of_lt_of_le (by omega) (A_large hu)
  refine (Nat.mul_lt_mul_of_pos_right h (A_pos _)).trans_le ?_
  rw [← sq, A_next hu, A_next (by omega : 65536 ≤ u+1), ← pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (gridExp_step u))

theorem A_double (hu : 65536 ≤ u) :
    2*A (u+1) < A (u+2) :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (K_pos _))) (A_step hu)

theorem gridExp_margin (hu : 65536 ≤ u) :
    gridExp u + 2 ≤ widthLog u (2*u^4)*n u*(2*u^4+1) := by
  have he := (width_bounds hu (le_refl (2*u^4))).2
  rw [show (2*u^4)^2/2 = 2*u^8 by
    rw [show (2*u^4)^2 = 4*u^8 by ring]; omega] at he
  have h7 := monoPow hu (by decide : 7 ≤ 8)
  have h8 : 4*u^8-2*u^7 ≤ widthLog u (2*u^4)*n u := by omega
  have h11 : 2 ≤ u^11 := le_trans (show 2 ≤ u by omega) (Nat.le_self_pow (by decide : 11 ≠ 0) _)
  have h12 := monoPow hu (by decide : 11 ≤ 12)
  refine le_trans ?_ (Nat.mul_le_mul h8 (Nat.le_succ _))
  rw [Nat.sub_mul, show 4*u^8*(2*u^4)=8*u^12 by ring,
    show 2*u^7*(2*u^4)=4*u^11 by ring]
  unfold gridExp
  omega

theorem A_prime (hu : 65536 ≤ u)
    (hp : Q u (2*u^4) ^ (b u (2*u^4)^n u) ≤ 2*p) :
    100*K (u+3)^2*A (u+1) < p := by
  have hb : 2 ≤ B u (2*u^4) := le_trans
    (Nat.le_self_pow (by positivity : 6*(u+1)^8 ≠ 0) _) (B_ge hu le_rfl)
  have hpow : A (u+1)^4 ≤ 2*p := by
    rw [Q_pow] at hp
    refine le_trans ?_ hp
    rw [A_next hu, ← pow_mul, b, ← pow_mul, ← pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left hb _)
    apply Nat.pow_le_pow_right (by decide)
    rw [show 2^gridExp u * 4 = 2^(gridExp u+2) by rw [pow_add]; rfl, ← Nat.mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (gridExp_margin hu)
  have hsq : 2 < A (u+1)^2 := by
    have h1 := A_large hu
    have h2 := pow_pos (K_pos (u+3)) 2
    exact lt_of_lt_of_le (by decide : 2 < 3^2) (Nat.pow_le_pow_left (by omega) 2)
  have h4 : 2 * A (u+1)^2 < A (u+1)^4 := by
    rw [show A (u+1)^4=A (u+1)^2*A (u+1)^2 by ring]
    exact Nat.mul_lt_mul_of_pos_right hsq (by omega)
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (A_large hu)) ?_
  rw [← sq]
  omega

end Scales.Convolution.Num
