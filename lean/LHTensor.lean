import LHInterp
import LLInterp

/-! Uniform interpolation bounds on the tensor grid. -/
noncomputable section
namespace Scales.Convolution.Hankel
open Finset
open scoped Classical

variable {n D : ℕ}

open Polynomial

theorem lw_inverse (x : Fin D → ℝ) (hx : Function.Injective x) (k i : Fin D) :
    ∑ r, lw x k r * (x r)^i.val = if k = i then 1 else 0 := by
  have e := congrArg (fun p : ℝ[X] => p.coeff k.val)
    (eq_lagPoly univ x hx ((X : ℝ[X])^i.val) (by simp))
  simp only [lagPoly, finsetSum_coeff, coeff_C_mul, eval_pow, eval_X, coeff_X_pow,
    Fin.val_inj] at e
  rw [e]
  apply sum_congr rfl
  intro j _
  have hl : basis univ x j = C (lagDen univ x j)⁻¹ * lagNum univ x j := by
    simp only [basis, divisor, lagNum, lagDen, prod_mul_distrib, ← map_prod, prod_inv_distrib]
  rw [lw, hl, coeff_C_mul, div_eq_mul_inv]
  ring

theorem grid_card : Fintype.card (Grid n D) = D^n := by
  simp [Grid]

private theorem matrix_bound (A : Fin n → ℝ)
    (f : Fin n → ℝ) (hf : ∀ v, |f v| ≤ A v ^ D) :
    |∏ v, f v| ≤ ∏ v, A v ^ D := by
  rw [abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun v _ => hf v)

private theorem dot_bound (f g : Grid n D → ℝ) (X Y : ℝ)
    (hf : ∀ i, |f i| ≤ X) (hg : ∀ i, |g i| ≤ Y) :
    |∑ i, f i * g i| ≤ ((D^n:ℕ):ℝ) * X * Y := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Grid n D, X * Y := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hf i) (hg i) (abs_nonneg _) ((abs_nonneg _).trans (hf i))
    _ = _ := by rw [sum_const, card_univ, grid_card, nsmul_eq_mul, mul_assoc]

theorem tensor_bounds (x : Fin n → Fin D → ℝ)
    (hi : ∀ v k i, ∑ r, lw (x v) k r * (x v r)^i.val = if k = i then 1 else 0)
    (hs : ∀ v r s, r ≠ s → 1 ≤ |x v r - x v s|)
    (A : Fin n → ℝ) (ha : ∀ v, 1 ≤ A v)
    (hA : ∀ v r, 1 + |x v r| ≤ A v)
    (W M : ℝ) (hw : ∏ v, A v ^ D ≤ W)
    (z : Grid n D → ℝ) (hm : ∀ i, |z i| ≤ M) (k : Grid n D) :
    let H : ℝ := ((D^n:ℕ):ℝ)
    let S := ∑ r, (value x z r)^2
    z k ^ 2 ≤ (H * W)^2 * S ∧ S ≤ H * (H * W * M)^2 := by
  dsimp only
  constructor
  · have hne : (univ : Finset (Grid n D)).Nonempty := ⟨k, mem_univ _⟩
    obtain ⟨r,_,hr⟩ := exists_max_image univ (fun i => |value x z i|) hne
    have hwt (i : Grid n D) : |wt x k i| ≤ W :=
      (matrix_bound A _ (fun v => lw_bound (x v) (A v) (ha v)
        (hA v) (hs v) (k v) (i v))).trans hw
    have he := dot_bound (wt x k) (value x z) W |value x z r| hwt
      (fun i => hr i (mem_univ i))
    rw [tensor_inverse x hi] at he
    have he' := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs, mul_pow, sq_abs] at he'
    refine he'.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact single_le_sum (f := fun i => (value x z i)^2)
      (fun _ _ => sq_nonneg _) (mem_univ r)
  · have hmon (r i : Grid n D) : |mon x r i| ≤ W := by
      refine (matrix_bound A _ ?_).trans hw
      intro v
      rw [abs_pow]
      have ha' : |x v (r v)| ≤ A v := le_trans (le_add_of_nonneg_left zero_le_one) (hA v _)
      exact (pow_le_pow_left₀ (abs_nonneg _) ha' _).trans
        (pow_le_pow_right₀ (ha v) (i v).isLt.le)
    rw [← grid_card (n := n) (D := D), ← card_univ, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i _
    have hv := dot_bound _ _ _ _ (hmon i) hm
    rw [card_univ, grid_card]
    simpa only [value, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hv 2

end Scales.Convolution.Hankel
