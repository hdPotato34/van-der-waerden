import LNParams

/-! Bounding the dimension, the branching factor and the base. -/
namespace Scales.Convolution.Num

variable {u t k : ℕ}

theorem K_mono {i j : ℕ} (h : i ≤ j) : K i ≤ K j :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))

theorem K_pos (u : ℕ) : 0 < K u := by unfold K; positivity

theorem B_pos (u t : ℕ) : 0 < B u t := pow_pos (K_pos _) _

theorem B_ge (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) : K (u+1) ≤ B u t := by
  have h : 0 < b u t := lt_of_lt_of_le (by decide : 0 < 2) (b_lower hu ht)
  exact (K_mono (by omega : u+1 ≤ u+3)).trans (Nat.le_self_pow (by positivity) _)

theorem k_power (hk' : k ≤ K (u+1)) : k^(100*b u t^2) ≤ B u t :=
  Nat.pow_le_pow_left (hk'.trans (K_mono (by omega : u+1 ≤ u+3))) _

theorem k_power_large (hk' : k ≤ K (u+3)) : k^(100*b u t^2) ≤ B u t :=
  Nat.pow_le_pow_left hk' _

theorem m_bound (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) :
    m u t ≤ K u := by
  have h6 : 65536*u^6 ≤ u^7 := ratio hu 6
  have hw := (width_bounds hu ht).1
  have h7 := monoPow hu (by decide : 7 ≤ 8)
  have h3 : 3*t*n u ≤ 6*u^6 := by
    exact (Nat.mul_le_mul_right (n u) (Nat.mul_le_mul_left 3 ht)).trans
      (le_of_eq (by unfold n; ring))
  unfold m D b K
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (by decide : 5 ≤ 2^3) t)) _).trans ?_
  rw [← pow_mul, ← pow_add, ← pow_mul, Nat.add_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem v_bound (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) :
    v u t ≤ 2^(6*u^8 - u^7 + 50*u^6) := by
  have h4 := monoPow hu (by decide : 4 ≤ 6)
  have h6 := upow hu 6
  have hw := (width_bounds hu ht).1
  have h7 := monoPow hu (by decide : 7 ≤ 8)
  have hs := depth_sq ht
  have h3 : 3*t*n u ≤ 6*u^6 :=
    (Nat.mul_le_mul_right (n u) (Nat.mul_le_mul_left 3 ht)).trans
      (le_of_eq (by unfold n; ring))
  unfold v m D b
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (by decide : 5 ≤ 2^3) t)) _)).trans ?_
  rw [← pow_mul, ← pow_add, ← pow_mul, Nat.add_mul, ← pow_add]
  rw [show (t+5)*(t+6)=t^2+11*t+30 by ring]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem v_small (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) :
    v u t ≤ K u := by
  have : 65536*u^6 ≤ u^7 := ratio hu 6
  have := monoPow hu (by decide : 7 ≤ 8)
  exact (v_bound hu ht).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem w_bound (hu : 65536 ≤ u) : w u+1 ≤ 2^(40*u) := by
  have nu : n u = u^2 := rfl
  have tn : T u+1 ≤ u^13 := by
    have h : 65536*u^12 ≤ u^13 := ratio hu 12
    have h' := upow hu 12
    unfold T
    omega
  have rn : 300*n u+1 ≤ u^3 := by
    have h : 65536*u^2 ≤ u^3 := ratio hu 2
    have h' := upow hu 2
    omega
  have hw : w u ≤ u^18 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) tn) rn).trans
      (le_of_eq (by unfold n; ring))
  have h19 : 65536*u^18 ≤ u^19 := ratio hu 18
  have hh : w u+1 ≤ u^19 := by have := upow hu 18; omega
  refine hh.trans ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ?_)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem n_bound (_hu : 65536 ≤ u) : n u ≤ 2^(2*u) := by
  unfold n
  refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ?_
  rw [← pow_mul, Nat.mul_comm]

theorem H_bound (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) :
    H u t ≤ 2^(24*u^6) := by
  have hd : 0 < D u t := by unfold D b; positivity
  have hn := n_pos hu
  have h : H u t ≤ 2^7*n u*D u t := by
    unfold H
    have : 1 ≤ n u * D u t := Nat.mul_pos hn hd
    rw [Nat.mul_assoc, Nat.mul_assoc]
    omega
  have h6 : u ≤ u^6 := Nat.le_self_pow (by decide) _
  refine h.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ (n_bound hu))
    (D_bound hu ht)).trans ?_)
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem grid_power (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) :
    (2*n u*D u t^n u+2)^8 ≤ B u t := by
  have hp : 0 < n u * m u t := by
    have := n_pos hu
    unfold m D b
    positivity
  have hb : 2*n u*D u t^n u+2 ≤ 2^2*n u*m u t := by
    change 2*n u*m u t+2 ≤ _
    rw [Nat.mul_assoc, Nat.mul_assoc]
    omega
  have h8 : u ≤ u^8 := Nat.le_self_pow (by decide) _
  have h8' : u^8 ≤ (u+3)^8 := Nat.pow_le_pow_left (by omega) 8
  have h1 : 0 < b u t^2 := by unfold b; positivity
  refine (Nat.pow_le_pow_left (hb.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (n_bound hu))
    (m_bound hu ht))) _).trans ?_
  unfold B K
  rw [← pow_add, ← pow_add, ← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hh := Nat.le_mul_of_pos_right (6*(u+3)^8*100) h1
  rw [← Nat.mul_assoc]
  omega

end Scales.Convolution.Num
