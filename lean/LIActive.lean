import LICut
import LISplit
import LNGrid

/-! Extend the constant-suffix test to every progression in its band. -/
namespace Scales.Convolution.Num
open Pieces

def InBand (u d : ℕ) : Prop := A u ≤ d ∧ d < A (u+1)

variable {β : ℕ → Type} {W : ∀ j, ℤ → β j} {f : ℤ → Bool}
  (hw : ∀ j (x y : ℤ), x / (A j:ℤ) = y / (A j:ℤ) → W j x = W j y)
  (hf : BandSigned W InBand f)
include hw hf

theorem piece_bound {u : ℕ} (hu : 65536 ≤ u) (a : ℤ) (d : ℕ) (hd : InBand u d)
    (k : ℕ) (hk : k ≤ K (u+3)) {c : ℤ}
    (h : ∀ i : Fin k, (a+(i.val:ℤ)*d)/(A (u+2):ℤ) = c) :
    |total f a d k| ≤ 1/(2:ℝ)^u * K (u+3) := by
  by_cases hs : 1/(2:ℝ)^u * K (u+3) ≤ (k:ℝ)
  · rw [← score_eq]
    refine (hf u hu a d hd k hs hk ?_).le.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity))
    intro j hj i l
    exact hw _ _ _ (coarser (A_dvd hj) ((h i).trans (h l).symm))
  · exact (trivial_bound f a d k).trans (le_of_not_ge hs)

theorem short_discrepancy {u : ℕ} (hu : 65536 ≤ u) (a : ℤ) (d : ℕ) (hd : InBand u d)
    (k : ℕ) (hk : k ≤ K (u+3)) :
    |total f a d k| ≤ 3/(2:ℝ)^u * K (u+3) := by
  have hspan : k*d < A (u+2) :=
    (Nat.mul_le_mul (show k ≤ 2*K (u+3) by omega) hd.2.le).trans_lt (A_step hu)
  obtain ⟨c,hc,h1,h2⟩ := cut a hspan
  have he := Pieces.split f a d c (k-c)
  rw [Nat.add_sub_of_le hc] at he
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add
    (piece_bound hw hf hu a d hd c (hc.trans hk) h1)
    (piece_bound hw hf hu _ d hd (k-c) (by omega) h2)).trans ?_)
  rw [← add_mul,← add_div]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num)
    (by positivity)) (by positivity)

theorem active_discrepancy {u : ℕ} (hu : 65536 ≤ u) (a : ℤ) (d : ℕ) (hd : InBand u d)
    (k : ℕ) (hk : K (u+3) ≤ k) :
    |Balance.score (fun i : Fin k => a + (i.val:ℤ)*(d:ℤ)) f| ≤ 6/(2:ℝ)^u * k := by
  rw [score_eq]
  have h := Pieces.long (K_pos (u+3)) (fun x r hr =>
    short_discrepancy hw hf hu x d hd r hr) a k hk
  exact h.trans (le_of_eq (by ring))

#print axioms active_discrepancy
end Scales.Convolution.Num
