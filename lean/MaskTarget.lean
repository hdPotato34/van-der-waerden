import MaskFejer
import AdmissibleProduct

/-! The graph contribution to the sixteenth spectral moment. -/
noncomputable section
namespace Scales.Upper.Mask
open Finset Fourier Admissible
open scoped BigOperators ComplexConjugate
variable {p : ℕ} [NeZero p]
local notation "F" => ZMod p

def onGraph (ψ : F → F) (w : F → ℝ) (x r : F) := if r = ψ x then w x else 0

theorem graph_R8 (ψ : F → F) (w : F → ℝ) :
    R8 (onGraph ψ w) = (p:ℝ) * 𝔼 x : Fin 16 → F,
      if signSum x = 0 ∧ signSum (ψ ∘ x) = 0 then ∏ i, w (x i) else 0 := by
  unfold R8
  congr 1
  apply expect_congr rfl
  intro x _
  rw [sum_eq_single (ψ ∘ x)]
  · simp [onGraph]
  · intro r _ hr
    have : ∃ i, r i ≠ ψ (x i) := by
      by_contra! he
      exact hr (funext he)
    obtain ⟨i,hi⟩ := this
    rw [prod_eq_zero (mem_univ i) (by simp [onGraph, hi]), ite_self]
  · simp

private theorem sign_power (a : ℂ) :
    (∏ i : Fin 16, if i.val < 8 then a else conj a) = ((‖a‖^16 : ℝ) : ℂ) := by
  rw [Fin.prod_univ_add (a := 8) (b := 8)]
  simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.isLt, ite_true,
    Nat.not_lt.mpr (Nat.le_add_right _ _), ite_false, prod_const, card_univ,
    Fintype.card_fin, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow, ← pow_mul]

private theorem sign_expand (f : F → ℂ) :
    ((‖𝔼 y, f y‖^16 : ℝ) : ℂ) = 𝔼 x : Fin 16 → F,
      ∏ i, if i.val < 8 then f (x i) else conj (f (x i)) := by
  have he (i : Fin 16) : (if i.val < 8 then (𝔼 y, f y) else conj (𝔼 y, f y)) =
      𝔼 y, if i.val < 8 then f y else conj (f y) := by
    by_cases h : i.val < 8
    · simp [h]
    simp only [h, ite_false, Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
  rw [← sign_power]
  simp only [he]
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, Fintype.prod_sum, prod_const,
    card_univ, Fintype.card_fin, Fintype.card_fun, Nat.cast_pow]

private theorem fourier_sixteen (ψ : F → F) (w : F → ℝ) (v u : F) :
    ((‖coeff (graph ψ w v) u‖^16 : ℝ) : ℂ) =
      𝔼 x : Fin 16 → F, ((∏ i, w (x i) : ℝ) : ℂ) *
        χ (v * signSum (ψ ∘ x)) * χ (u * (-signSum x)) := by
  rw [coeff, sign_expand]
  apply expect_congr rfl
  intro x _
  rw [Complex.ofReal_prod, signSum, signSum, ← sum_neg_distrib, mul_sum, mul_sum, χ_sum, χ_sum,
    ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [graph, Function.comp_apply, sign]
  by_cases hi : i.val < 8
  · simp [hi, conj_χ]
  · simp only [hi, ite_false, map_mul, Complex.conj_ofReal,
      Int.cast_neg, Int.cast_one, neg_mul, one_mul, mul_neg, neg_neg, conj_χ]

theorem graph_moment (ψ : F → F) (w : F → ℝ) :
    R8 (onGraph ψ w) = 𝔼 v, ∑ u, ‖coeff (graph ψ w v) u‖^16 := by
  rw [graph_R8]
  have he (v : F) : ∑ u, ‖coeff (graph ψ w v) u‖^16 =
      (p:ℝ) * 𝔼 u, ‖coeff (graph ψ w v) u‖^16 := by
    rw [show (p:ℝ) = (Fintype.card F : ℝ) by rw [ZMod.card], Fintype.card_mul_expect]
  simp only [he, ← mul_expect]
  congr 1
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_expect, fourier_sixteen]
  conv_rhs =>
    arg 2
    ext v
    rw [expect_comm]
  conv_rhs => rw [expect_comm]
  apply expect_congr rfl
  intro x _
  simp only [← mul_expect, ← expect_mul, χ_avg, neg_eq_zero]
  by_cases h : signSum x = 0 <;> by_cases h' : signSum (ψ ∘ x) = 0 <;> simp [h,h']

private theorem box_four (f : F → ℂ) : box f = ∑ u, ‖coeff f u‖^4 := by
  let q (v : F) := 𝔼 y, f y * conj (f (y+v))
  have he (b c : F) : (𝔼 a, f (b-a) * conj (f (c-a))) = q (c-b) := by
    apply Fintype.expect_equiv (Equiv.subLeft b)
    intro a
    change _ = f (b-a) * conj (f (b-a+(c-b)))
    rw [show b-a+(c-b) = c-a by ring]
  have hh : box f = 𝔼 v, ‖q v‖^2 := by
    simp only [box, he]
    calc
      _ = 𝔼 _ : F, 𝔼 v, ‖q v‖^2 := by
        apply expect_congr rfl
        intro b _
        exact Fintype.expect_equiv (Equiv.subRight b) _ _ fun _ => rfl
      _ = _ := Fintype.expect_const _
  have hc (r : F) : coeff q (-r) = ((‖coeff f r‖^2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, coeff, coeff]
    have hcon (u : F → ℂ) : conj (𝔼 y, u y) = 𝔼 y, conj (u y) := by
      simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_natCast, map_sum]
    rw [hcon, Fintype.expect_mul_expect]
    simp only [q, expect_mul]
    conv_lhs => rw [expect_comm]
    apply expect_congr rfl
    intro y _
    apply Fintype.expect_equiv (Equiv.addLeft y)
    intro v
    simp only [show Equiv.addLeft y v = y+v from rfl, map_mul, conj_χ, neg_mul, neg_neg]
    rw [show r*v = -(r*y) + r*(y+v) by ring, χ_add]
    ring
  rw [hh, ← parseval]
  symm
  apply Fintype.sum_equiv (Equiv.neg F)
  intro r
  change _ = ‖coeff q (-r)‖^2
  rw [hc, Complex.norm_of_nonneg (sq_nonneg _), ← pow_mul]

private theorem raise (f : F → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1) (k : ℕ) :
    (∑ u, ‖coeff f u‖^(k+1))^2 ≤ ∑ u, ‖coeff f u‖^(k*2) := by
  simp only [pow_succ' _ k, pow_mul]
  exact (sum_mul_sq_le_sq_mul_sq univ (fun u => ‖coeff f u‖)
    (fun u => ‖coeff f u‖^k)).trans
      (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) (Fourier.mass hf))

private theorem power_eight (f : F → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1) :
    (box f)^8 ≤ ∑ u, ‖coeff f u‖^16 := by
  have h1 : (box f)^2 ≤ ∑ u, ‖coeff f u‖^6 := by
    rw [box_four]
    exact raise _ hf 3
  have h2 := (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans (raise _ hf 5)
  have h3 := (pow_le_pow_left₀ (sq_nonneg _) h2 2).trans (raise _ hf 9)
  rw [← pow_mul, ← pow_mul] at h3
  apply h3.trans
  apply sum_le_sum
  intro u _
  have hu : ‖coeff f u‖ ≤ 1 :=
    (RCLike.norm_expect_le (K := ℂ)).trans
      (expect_le univ_nonempty fun t _ => by simp [hf t])
  exact pow_le_pow_of_le_one (norm_nonneg _) hu (by decide)

theorem mean_dyadic {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) (k : ℕ) :
    (𝔼 i, f i)^(2^k : ℕ) ≤ 𝔼 i, f i^(2^k : ℕ) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ' (2:ℕ) k, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (mean_square f) _).trans (ih (fun i => f i ^ 2))

theorem lower {ψ : F → F} {w : F → ℝ} {γ : ℝ} (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hp : γ^8 * (𝔼 t, w t)^4 ≤ 𝔼 a, 𝔼 b, 𝔼 c, if ψ a + ψ b = ψ c + ψ (a+b-c)
      then w a * w b * w c * w (a+b-c) else 0) :
    γ^64 * (𝔼 x, w x)^32 ≤ R8 (onGraph ψ w) := by
  rw [← graph_box] at hp
  rw [graph_moment, show 64 = 8*8 by decide, show 32 = 4*8 by decide,
    pow_mul, pow_mul _ 4, ← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) hp 8).trans
  apply (mean_dyadic _ 3).trans
  apply expect_le_expect
  intro v _
  apply power_eight
  intro t
  rw [graph, norm_mul, norm_χ, mul_one, Complex.norm_of_nonneg (hw t).1]
  exact (hw t).2

#print axioms lower
end Scales.Upper.Mask
