import LNSize
import Mathlib.NumberTheory.Bertrand

/-! A prime near the end of the available interval. -/
namespace Scales.Convolution.Num

instance DNeZero (u t : ℕ) : NeZero (D u t) := by
  constructor
  unfold D b
  positivity

variable {u t : ℕ}

theorem prime (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) :
    ∃ p : ℕ, Nat.Prime p ∧ K (u+3) < p ∧
      Q u t ^ (b u t ^ n u) ≤ 2*p ∧ p ≤ Q u t ^ (b u t ^ n u) := by
  let X := Q u t ^ (b u t ^ n u)
  have hk : 2 ≤ K (u+3) := Nat.le_self_pow (by positivity) _
  have hsq : K (u+3)^2 ≤ B u t := by
    have hb := b_lower hu ht
    have h1 : 0 < b u t ^ 2 := by positivity
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hBX : B u t ≤ X := by
    have h1 : 0 < b u t ^ n u := by unfold b; positivity
    exact (Nat.le_self_pow (by positivity : (b u t ^ n u)^t ≠ 0) _).trans
      (Nat.le_self_pow h1.ne' _)
  have hX : 2*K (u+3) ≤ X :=
    (Nat.mul_le_mul_right (K (u+3)) hk).trans ((sq _).symm.le.trans (hsq.trans hBX))
  obtain ⟨p,hp,hl,hr⟩ := Nat.exists_prime_lt_and_le_two_mul (X/2) (by omega)
  refine ⟨p,hp,by omega,?_,?_⟩
  · change X ≤ 2*p
    omega
  · change p ≤ X
    omega

#print axioms prime
end Scales.Convolution.Num
