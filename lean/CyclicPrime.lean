import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Scales

theorem choose_cyclic_prime {k D S : ℕ} {x : ℝ} (hk : 100 ≤ k) (hD : 1 ≤ D) (hDS : D ≤ S)
    (h : Real.exp (2*x) ≤ ((((k^100)^S)^D : ℕ):ℝ)) :
    ∃ N : ℕ, Nat.Prime N ∧ k ≤ N ∧ N ≤ ((k^100)^S/2)^D ∧ Real.exp x ≤ N := by
  let a := (k^50)^S
  have hk' : 1 ≤ k := by omega
  have ha : k ≤ a := (le_self_pow₀ hk' (show (50 : ℕ) ≠ 0 by decide)).trans
    (le_self_pow₀ (Nat.one_le_pow _ _ hk') (by omega : S ≠ 0))
  have h2 : (k^100)^S = a^2 := by
    change (k^(50*2))^S = ((k^50)^S)^2
    rw [pow_mul k 50 2, ← pow_mul (k^50) 2 S, Nat.mul_comm 2 S, pow_mul (k^50) S 2]
  have h₀ : k ≤ a^D := ha.trans (le_self_pow₀ (by omega) (by omega))
  obtain ⟨N,hN,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (a^D) (by omega)
  refine ⟨N,hN,by omega,hu.trans ?_,?_⟩
  · have ht : 2*a ≤ (k^100)^S/2 := by
      rw [h2, Nat.le_div_iff_mul_le (by decide : 0 < 2), sq]
      nlinarith
    have ht' : 2 ≤ (2:ℕ)^D := le_self_pow₀ (by decide) (by omega)
    exact (Nat.mul_le_mul_right _ ht').trans (by rw [← mul_pow]; exact Nat.pow_le_pow_left ht _)
  · rw [h2, ← pow_mul, Nat.mul_comm 2 D, pow_mul, Nat.cast_pow, two_mul, Real.exp_add] at h
    have h₁ : Real.exp x ≤ ((a^D:ℕ):ℝ) := by
      nlinarith [show (0:ℝ) ≤ ((a^D:ℕ):ℝ) by positivity]
    exact h₁.trans (by exact_mod_cast hl.le)

theorem cyclic_indices {k N : ℕ} (hN : Nat.Prime N) (hk : k ≤ N) (a d : ℕ)
    (hd : 0 < d) (hdN : d < N) (i j : Fin k) (hij : i < j) :
    (a+i.val*d)%N ≠ (a+j.val*d)%N := by
  intro h
  have hp := (hN.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hd hdN)
  have hi : i.val ≡ j.val [MOD N] :=
    Nat.ModEq.cancel_right_of_coprime hp (Nat.ModEq.add_left_cancel' a h)
  change i.val%N = j.val%N at hi
  rw [Nat.mod_eq_of_lt (i.isLt.trans_le hk), Nat.mod_eq_of_lt (j.isLt.trans_le hk)] at hi
  exact (ne_of_lt (show i.val < j.val from hij)) hi

end Scales
#print axioms Scales.choose_cyclic_prime
#print axioms Scales.cyclic_indices
