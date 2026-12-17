import Admissible

/-! Two Cauchy–Schwarz steps give the weighted parallelogram count. -/
noncomputable section
namespace Scales.Upper.Admissible
open Finset Fourier
open scoped BigOperators ComplexConjugate
variable {p : ℕ} [NeZero p]
local notation "F" => ZMod p

private theorem conj_mean {I : Type} [Fintype I] (f : I → ℂ) :
    conj (𝔼 i, f i) = 𝔼 i, conj (f i) := by
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

theorem mean_square {I : Type} [Fintype I] [Nonempty I] (g : I → ℝ) :
    (𝔼 i, g i)^2 ≤ 𝔼 i, g i^2 := by
  simpa only [one_mul, one_pow, Fintype.expect_const] using
    expect_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) g

theorem weighted_square {I : Type} [Fintype I] [Nonempty I] (u v : I → ℂ)
    (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖𝔼 i, u i * v i‖^2 ≤ 𝔼 i, ‖v i‖^2 := by
  apply le_trans _ (mean_square _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply expect_le_expect
  intro i _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hu i)

private theorem sq_expand (D W : F → ℂ) :
    (𝔼 a, ‖𝔼 b, D b * W (b-a)‖^2) =
      (𝔼 b, 𝔼 c, D b * conj (D c) * 𝔼 a, W (b-a) * conj (W (c-a))).re := by
  have he (a : F) : ‖𝔼 b, D b * W (b-a)‖^2 =
      (𝔼 b, 𝔼 c, D b * conj (D c) * (W (b-a) * conj (W (c-a)))).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, conj_mean, Fintype.expect_mul_expect]
    apply congrArg Complex.re
    apply expect_congr rfl
    intro b _
    apply expect_congr rfl
    intro c _
    rw [map_mul]
    ring
  simp only [he, ← Complex.re_expect, mul_expect]
  rw [expect_comm]
  apply congrArg Complex.re
  apply expect_congr rfl
  intro b _
  rw [expect_comm]

def box (W : F → ℂ) : ℝ :=
  𝔼 b, 𝔼 c, ‖𝔼 a, W (b-a) * conj (W (c-a))‖^2

theorem box_nonneg (W : F → ℂ) : 0 ≤ box W :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

theorem box_bound (A D W : F → ℂ) (hA : ∀ t, ‖A t‖ ≤ 1) (hD : ∀ t, ‖D t‖ ≤ 1) :
    ‖𝔼 x, 𝔼 t, A x * D (x+t) * W t‖^4 ≤ box W := by
  have he : (𝔼 x, 𝔼 t, A x * D (x+t) * W t) =
      𝔼 x, A x * 𝔼 b, D b * W (b-x) := by
    apply expect_congr rfl
    intro x _
    rw [mul_expect]
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun t => by simp [mul_assoc]
  rw [he, show 4 = 2*2 by decide, pow_mul]
  have h := weighted_square A (fun x => 𝔼 b, D b * W (b-x)) hA
  rw [sq_expand] at h
  apply (pow_le_pow_left₀ (sq_nonneg _) (h.trans (Complex.re_le_norm _)) _).trans
  unfold box
  rw [← expect_product', ← expect_product', univ_product_univ]
  exact weighted_square (fun bc : F × F => D bc.1 * conj (D bc.2))
    (fun bc => 𝔼 a, W (bc.1-a) * conj (W (bc.2-a))) fun bc => by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hD _)).trans (hD _)

private theorem box_eq (W : F → ℂ) :
    box W = 𝔼 i, 𝔼 j, 𝔼 k, (W i * W j * conj (W k) * conj (W (i+j-k))).re := by
  have he (b c : F) :
      ‖𝔼 a, W (b-a) * conj (W (c-a))‖^2 =
      𝔼 a, 𝔼 j, (W (b-a) * W j * conj (W (c-a)) * conj (W (b-a + j - (c-a)))).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, conj_mean, Fintype.expect_mul_expect, Complex.re_expect]
    apply expect_congr rfl
    intro a _
    rw [Complex.re_expect]
    apply Fintype.expect_equiv (Equiv.subLeft c)
    intro d
    simp only [Equiv.subLeft_apply, map_mul, starRingEnd_self_apply,
      show b-a + (c-d) - (c-a) = b-d by ring]
    congr 1
    ring
  simp only [box, he]
  conv_lhs =>
    arg 2
    ext b
    rw [expect_comm]
  rw [expect_comm]
  symm
  apply Eq.trans (Fintype.expect_const (ι := F) _).symm
  apply expect_congr rfl
  intro a _
  symm
  apply Fintype.expect_equiv (Equiv.subRight a)
  intro b
  rw [expect_comm]
  apply expect_congr rfl
  intro j _
  exact Fintype.expect_equiv (Equiv.subRight a) _ _ fun _ => rfl

def graph (ψ : F → F) (w : F → ℝ) (v t : F) := (w t : ℂ) * χ (v * ψ t)

theorem graph_box (ψ : F → F) (w : F → ℝ) :
    (𝔼 v, box (graph ψ w v)) =
      𝔼 a, 𝔼 b, 𝔼 c, if ψ a + ψ b = ψ c + ψ (a+b-c)
        then w a * w b * w c * w (a+b-c) else 0 := by
  simp only [box_eq]
  rw [expect_comm]
  apply expect_congr rfl
  intro a _
  rw [expect_comm]
  apply expect_congr rfl
  intro b _
  rw [expect_comm]
  apply expect_congr rfl
  intro c _
  let d := a+b-c
  let u := ψ a + ψ b - (ψ c + ψ d)
  let m := w a * w b * w c * w d
  have he (v : F) : graph ψ w v a * graph ψ w v b * conj (graph ψ w v c) *
      conj (graph ψ w v d) = (m : ℂ) * χ (v*u) := by
    simp only [graph, map_mul, Complex.conj_ofReal, conj_χ, m, Complex.ofReal_mul]
    rw [show v*u = v*ψ a + v*ψ b + -(v*ψ c) + -(v*ψ d) by unfold u; ring,
      χ_add, χ_add, χ_add]
    ring
  change (𝔼 v, (graph ψ w v a * graph ψ w v b * conj (graph ψ w v c) *
      conj (graph ψ w v d)).re) = if ψ a + ψ b = ψ c + ψ d then m else 0
  simp only [he]
  rw [← Complex.re_expect, Fintype.expect_eq_sum_div_card, ← mul_sum, orthogonality, ZMod.card]
  simp only [u, sub_eq_zero]
  split <;> simp [NeZero.ne (p : ℂ)]

#print axioms box_bound
#print axioms graph_box
end Scales.Upper.Admissible
