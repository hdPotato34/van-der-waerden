import LISplit

/-! The residue classes of the slot number each have one of two lengths. -/
namespace Scales.Convolution.Pieces
open Finset

theorem rectangle (f : ℤ → Bool) (a : ℤ) (d h q : ℕ) :
    total f a d (h*q) =
      ∑ i ∈ range h, total f (a+(i:ℤ)*d) (h*d) q := by
  induction q with
  | zero => simp [total]
  | succ q ih =>
    rw [Nat.mul_succ,split,ih]
    simp only [total,sum_range_succ (n := q),sum_add_distrib]
    congr 1
    refine sum_congr rfl ?_
    intro i _
    congr 2
    push_cast
    ring

theorem rectangle_extra (f : ℤ → Bool) (a : ℤ) (d h q r : ℕ) (hr : r ≤ h) :
    total f a d (h*q+r) =
    (∑ i ∈ range r, total f (a+(i:ℤ)*d) (h*d) (q+1)) +
    ∑ i ∈ Ico r h, total f (a+(i:ℤ)*d) (h*d) q := by
  rw [split,rectangle,← sum_range_add_sum_Ico _ hr,add_right_comm]
  congr 1
  unfold total
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_range_succ]
  congr 3
  push_cast
  ring

theorem residue_bound {f : ℤ → Bool} {d h k N : ℕ} {δ : ℝ}
    (hh : 0 < h) (hk : h*N ≤ k)
    (hbound : ∀ a q, N ≤ q → |total f a (h*d) q| ≤ δ*q)
    (a : ℤ) : |total f a d k| ≤ δ*k := by
  let q := k/h
  let r := k%h
  have hq : N ≤ q := (Nat.le_div_iff_mul_le hh).mpr (by rw [mul_comm]; exact hk)
  have hr : r ≤ h := (Nat.mod_lt k hh).le
  have he : h*q+r = k := Nat.div_add_mod _ _
  have he' := rectangle_extra f a d h q r hr
  rw [he] at he'
  rw [he']
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun i _ => hbound _ (q+1) (by omega))))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => hbound _ q hq)))).trans ?_
  rw [sum_const,sum_const,card_range,Nat.card_Ico,nsmul_eq_mul,nsmul_eq_mul,← he]
  push_cast
  rw [Nat.cast_sub hr]
  exact le_of_eq (by ring)

end Scales.Convolution.Pieces
