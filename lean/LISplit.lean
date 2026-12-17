import LSBandSpec
import LNSize

/-! Progression sums and partitions into consecutive pieces. -/
noncomputable section
namespace Scales.Convolution.Pieces
open Finset

def total (f : ℤ → Bool) (a : ℤ) (d k : ℕ) : ℝ :=
  ∑ i ∈ range k, Balance.sign (f (a+(i:ℤ)*d))

theorem score_eq (f : ℤ → Bool) (a : ℤ) (d k : ℕ) :
    Balance.score (fun i : Fin k => a + (i.val:ℤ)*(d:ℤ)) f = total f a d k :=
  Fin.sum_univ_eq_sum_range (fun i => Balance.sign (f (a+(i:ℤ)*d))) k

theorem trivial_bound (f : ℤ → Bool) (a : ℤ) (d k : ℕ) :
    |total f a d k| ≤ k := by
  unfold total
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [Balance.sign,apply_ite abs]

theorem split (f : ℤ → Bool) (a : ℤ) (d k r : ℕ) :
    total f a d (k+r) = total f a d k + total f (a+(k:ℤ)*d) d r := by
  unfold total
  rw [sum_range_add]
  simp only [Nat.cast_add, add_mul, add_assoc]

variable {f : ℤ → Bool} {d N : ℕ} {δ : ℝ}

theorem long_aux (hN : 0 < N) (hshort : ∀ a k, k ≤ N → |total f a d k| ≤ δ*N)
    (a : ℤ) (k : ℕ) :
    |total f a d k| ≤ δ*(k+N : ℝ) := by
  have he : 0 ≤ δ := by
    have h := (abs_nonneg _).trans (hshort a N le_rfl)
    exact nonneg_of_mul_nonneg_left h (by positivity : (0:ℝ)<N)
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    by_cases h : k ≤ N
    · exact (hshort a k h).trans (mul_le_mul_of_nonneg_left (by simp) he)
    have heq := split f a d N (k-N)
    rw [Nat.add_sub_of_le (by omega : N ≤ k)] at heq
    rw [heq]
    refine (abs_add_le _ _).trans ((add_le_add (hshort a N le_rfl)
      (ih (k-N) (by omega) _)).trans ?_)
    rw [Nat.cast_sub (by omega : N ≤ k)]
    exact le_of_eq (by ring)

theorem long (hN : 0 < N) (hshort : ∀ a k, k ≤ N → |total f a d k| ≤ δ*N)
    (a : ℤ) (k : ℕ) (hk : N ≤ k) :
    |total f a d k| ≤ 2*δ*k := by
  have he : 0 ≤ δ := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hshort a N le_rfl)) (by positivity : (0:ℝ)<N)
  have hk' : (N:ℝ) ≤ k := by exact_mod_cast hk
  exact (long_aux hN hshort a k).trans (by linarith only [mul_le_mul_of_nonneg_left hk' he])

end Scales.Convolution.Pieces
