import AdmissibleBox

/-! The weighted additive product inequality on every admissible line. -/
noncomputable section
namespace Scales.Upper.Admissible
open Finset Fourier
open scoped BigOperators ComplexConjugate
variable {p n : ℕ} [NeZero p] {Z : Type} [Fintype Z] {P : Law Z}
local notation "F" => ZMod p

private theorem conj_mean (f : F → ℂ) :
    conj (𝔼 i, f i) = 𝔼 i, conj (f i) := by
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

private theorem correlation (f : F → ℂ) (r : F) :
    ((‖coeff f r‖^2 : ℝ) : ℂ) =
      𝔼 v, 𝔼 y, f y * conj (f (y+v)) * χ (v*r) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, coeff, conj_mean,
    Fintype.expect_mul_expect, expect_comm univ univ
      (fun v y => f y * conj (f (y+v)) * χ (v*r))]
  apply expect_congr rfl
  intro y _
  symm
  apply Fintype.expect_equiv (Equiv.addLeft y)
  intro v
  simp only [show Equiv.addLeft y v = y+v from rfl, map_mul, conj_χ]
  rw [show v*r = -(r*y) + r*(y+v) by ring1, χ_add, neg_neg]
  ring1

private theorem resample (L : Line p P) (t y : F) (g : Z → ℂ) :
    P.avg (fun z => g (L.T t y z)) = P.avg g := by
  let e : Z ≃ Z := {
    toFun := L.T t y
    invFun := L.T (-t) (y+L.κ*t)
    left_inv := fun z => by rw [L.add, add_neg_cancel, L.zero]
    right_inv := fun z => by
      have h := L.add t (-t) (y+L.κ*t) z
      simpa [L.zero] using h
  }
  unfold Law.avg
  apply Fintype.sum_equiv e
  intro z
  change _ = (P.μ (L.T t y z) : ℂ) * g (L.T t y z)
  rw [L.preserve]

private theorem contraction {g : Z → ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ z, ‖g z‖ ≤ b) : ‖P.avg g‖ ≤ b := by
  unfold Law.avg
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ z, P.μ z * b := by
      apply sum_le_sum
      intro z _
      rw [norm_mul, Complex.norm_of_nonneg (P.pos _)]
      exact mul_le_mul_of_nonneg_left (hg z) (P.pos z)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left hb P.mass

private def U (L : Line p P) (v : F) (W : F → ℂ) :=
  𝔼 y, 𝔼 t, P.avg (L.value t y) * conj (P.avg (L.value t (y+v))) * W t

private def aPair (L : Line p P) (v y : F) (z z' : Z) (x : F) :=
  L.A (y + L.κ*x) (L.T x y z) * conj (L.A (y+v + L.κ*x) (L.T x (y+v) z'))

private def dPair (L : Line p P) (v y : F) (z z' : Z) (x : F) :=
  L.D (y + L.κ*x) (L.T x y z) * conj (L.D (y+v + L.κ*x) (L.T x (y+v) z'))

private def shifted (L : Line p P) (v : F) (W : F → ℂ) (y : F) (z z' : Z) (x t : F) :=
  aPair L v y z z' x * dPair L v y z z' (x+t) * W t

private theorem avg_pair (P : Law Z) (f g : Z → ℂ) (w : ℂ) :
    P.avg f * conj (P.avg g) * w =
      P.avg (fun z => P.avg (fun z' => f z * conj (g z') * w)) := by
  simp only [Law.avg, map_sum, map_mul, Complex.conj_ofReal, mul_sum, sum_mul]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro z' _
  ring1

private theorem shifted_avg (L : Line p P) (v : F) (W : F → ℂ) (x : F) :
    U L v W = 𝔼 y, 𝔼 t, P.avg (fun z => P.avg (fun z' => shifted L v W y z z' x t)) := by
  unfold U
  symm
  apply Fintype.expect_equiv (Equiv.addRight (L.κ*x))
  intro y
  apply expect_congr rfl
  intro t _
  change _ = P.avg (L.value t (y + L.κ*x)) * conj (P.avg (L.value t (y+L.κ*x+v))) * W t
  rw [add_right_comm y _ v, ← resample L x y (L.value t (y+L.κ*x)), ← resample L x (y+v) (L.value t (y+v+L.κ*x)),
    avg_pair]
  simp only [shifted, aPair, dPair, Line.value, L.add, map_mul]
  simp only [mul_add, add_assoc]
  unfold Law.avg
  apply sum_congr rfl
  intro z _
  congr 1
  apply sum_congr rfl
  intro z' _
  ring1

private theorem commute (P : Law Z) (f : F → Z → ℂ) :
    (𝔼 x, P.avg (f x)) = P.avg (fun z => 𝔼 x, f x z) := by
  simp only [Law.avg, expect_sum_comm, mul_expect]

private theorem shift (L : Line p P) (v : F) (W : F → ℂ) :
    U L v W = 𝔼 y, P.avg (fun z => P.avg (fun z' => 𝔼 x, 𝔼 t, shifted L v W y z z' x t)) := by
  calc
    _ = 𝔼 x : F, U L v W := (Fintype.expect_const _).symm
    _ = 𝔼 x : F, 𝔼 y, 𝔼 t, P.avg (fun z => P.avg (fun z' => shifted L v W y z z' x t)) :=
      expect_congr rfl fun x _ => shifted_avg L v W x
    _ = _ := by
      rw [expect_comm]
      apply expect_congr rfl
      intro y _
      simp only [commute]

private theorem product_bound {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a * conj b‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha

private theorem U_bound (L : Line p P) (v : F) (W : F → ℂ) :
    ‖U L v W‖^4 ≤ box W := by
  rw [shift, show 4 = 2*2 by decide, pow_mul,
    ← Real.le_sqrt (sq_nonneg _) (box_nonneg W),
    ← Real.le_sqrt (norm_nonneg _) (Real.sqrt_nonneg _)]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply expect_le univ_nonempty
  intro y _
  apply contraction (Real.sqrt_nonneg _)
  intro z
  apply contraction (Real.sqrt_nonneg _)
  intro z'
  rw [Real.le_sqrt (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.le_sqrt (sq_nonneg _) (box_nonneg _), ← pow_mul]
  exact box_bound (aPair L v y z z') (dPair L v y z z') W
    (fun _ => product_bound (L.hA _ _) (L.hA _ _))
    (fun _ => product_bound (L.hD _ _) (L.hD _ _))

private theorem expansion (m : Model p n P) (h : Fin n → F) (i : Fin n)
    (ψ : F → F) (w : F → ℝ) :
    ((𝔼 t, w t * ‖m.spectrum (Function.update h i t) (ψ t)‖^2 : ℝ) : ℂ) =
      𝔼 v, U (m.line h i) v (graph ψ w v) := by
  have fac (t y : F) : m.f (Function.update h i t) y = (m.line h i).value t y :=
    funext (m.factor h i t y)
  simp only [Complex.ofReal_expect, Complex.ofReal_mul, Model.spectrum, correlation,
    fac, U, graph, mul_expect]
  rw [expect_comm]
  apply expect_congr rfl
  intro v _
  rw [expect_comm]
  apply expect_congr rfl
  intro y _
  apply expect_congr rfl
  intro t _
  ring1

private theorem mean_fourth (f : F → ℂ) :
    ‖𝔼 v, f v‖^4 ≤ 𝔼 v, ‖f v‖^4 := by
  simp only [show 4 = 2*2 by decide, pow_mul]
  have hs := (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)
    (s := univ) (f := f)) 2).trans (mean_square _)
  exact (pow_le_pow_left₀ (sq_nonneg _) hs 2).trans (mean_square _)

theorem product {c : (Fin n → F) → F → ℂ} {γ : ℝ} (hc : IsAdmissible c)
    (h : Fin n → F) (i : Fin n) (ψ : F → F) (w : F → ℝ)
    (hγ : 0 ≤ γ) (hw : ∀ t, 0 ≤ w t)
    (hs : ∀ t, w t ≠ 0 → γ ≤ ‖c (Function.update h i t) (ψ t)‖) :
    γ^8 * (𝔼 t, w t)^4 ≤ 𝔼 a, 𝔼 b, 𝔼 d, if ψ a + ψ b = ψ d + ψ (a+b-d)
      then w a * w b * w d * w (a+b-d) else 0 := by
  obtain ⟨Z, _, P, m, rfl⟩ := hc
  rw [← graph_box, show 8 = 2*4 by decide, pow_mul, ← mul_pow]
  apply le_trans _ (expect_le_expect (s := univ) (fun v _ =>
    U_bound (m.line h i) v (graph ψ w v)))
  apply le_trans _ (mean_fourth (fun v => U (m.line h i) v (graph ψ w v)))
  apply pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (expect_nonneg (fun t _ => hw t)))
  rw [← expansion, Complex.norm_real, Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  rw [mul_expect]
  apply expect_le_expect
  intro t _
  by_cases ht : w t = 0
  · simp [ht]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ (hs t ht) _) (hw t)

#print axioms product
end Scales.Upper.Admissible
