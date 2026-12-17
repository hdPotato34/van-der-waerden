import LNGrid
import LLStair
import LSSigned

/-! On the active band the scaled, rounded radix labels have bounded
multiplicity on the entire progression. -/
namespace Scales.Convolution.Num

def lambda (u p : ℕ) := p / (10*(K (u+3))^2)

def sample (u p : ℕ) (a : ℤ) := (lambda u p:ℤ) * (a/(A u:ℤ))

theorem grid_floor (a : ℤ) (i d M : ℕ) :
    (a+(i:ℤ)*(d:ℤ))/(M:ℤ) = ⌊(a:ℝ)/M + ((d:ℝ)/M)*i⌋ := by
  rw [show (a:ℝ)/M + ((d:ℝ)/M)*i = ((a+(i:ℤ)*(d:ℤ) : ℤ):ℝ)/M by
    push_cast
    ring]
  rw [Int.floor_div_natCast, Int.floor_intCast]

private theorem multiplier_size {k p L : ℕ} (hL : 0 < L)
    (hp : 100*k^2*L < p) : 10*k^2 ≤ p :=
  (Nat.mul_le_mul_right _ (by decide : 10 ≤ 100)).trans
    ((Nat.le_mul_of_pos_right _ hL).trans hp.le)

private theorem span_bound {k p M L d : ℕ} (_hk : 2 ≤ k) (hM : 0 < M)
    (hd : d < L) (hp : 100*k^2*L < p) : (d:ℝ)/M*k+1 ≤ p := by
  have he : d*k < p := by
    rw [Nat.mul_comm]
    have hl : k ≤ 100*k^2 := (Nat.le_self_pow (by decide : 2 ≠ 0) k).trans
      (Nat.le_mul_of_pos_left _ (by decide))
    exact (Nat.mul_le_mul hl hd.le).trans_lt hp
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  refine (add_le_add_left (mul_le_mul_of_nonneg_right
    (div_le_self (by positivity : (0:ℝ) ≤ d) hm) (by positivity : (0:ℝ) ≤ k)) _).trans ?_
  exact_mod_cast (show d*k+1 ≤ p from he)

theorem step_mult {u p : ℕ} (hu : 65536 ≤ u) (hp : Nat.Prime p)
    (hl : Q u (2*u^4) ^ (b u (2*u^4)^n u) ≤ 2*p)
    (hsize : p ≤ Q u (2*u^4) ^ (b u (2*u^4)^n u))
    (a : ℤ) (d : ℕ) (hd : A u ≤ d ∧ d < A (u+1)) :
    Repeats (2^(2*u^4)) (fun i : Fin (K (u+3)) =>
      radixLabel (n u) (D u (2*u^4)) (b u (2*u^4)) (B u (2*u^4)) (H u (2*u^4))
        (2*u^4) (T u) p (sample u p (a+(i.val:ℤ)*(d:ℤ)))) := by
  have hk : 2 ≤ K (u+3) := Nat.le_self_pow (by positivity : 6*(u+3)^8 ≠ 0) 2
  have hc := A_prime hu hl
  have hm := multiplier_size (A_pos _) hc
  let y := fun i : Fin (K (u+3)) => (a+(i.val:ℤ)*(d:ℤ))/(A u:ℤ)
  have hf : ∀ i, y i = ⌊(a:ℝ)/A u + ((d:ℝ)/A u)*(i.val:ℝ)⌋ :=
    fun i => grid_floor a i.val d (A u)
  have hpos : (0:ℝ) < A u := by exact_mod_cast A_pos u
  have hd1 : 1 ≤ (d:ℝ)/A u := (one_le_div hpos).mpr (by exact_mod_cast hd.1)
  have hsep := floor_separated _ _ y hf hd1 (span_bound hk (A_pos u) hd.2 hc)
  intro J hJ
  exact radix_floor (N := D u (2*u^4)) (H := H u (2*u^4)) (T := T u)
    hk (n_pos hu) (b_lower hu le_rfl) (depth_le_b hu le_rfl) (le_refl _) (le_refl _)
    (k_power_large le_rfl) (grid_power hu le_rfl) (width_power hu le_rfl) (D_power hu le_rfl)
    hp hm hsize _ _ y hf hsep J hJ

end Scales.Convolution.Num
