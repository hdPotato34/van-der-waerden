import MaskRows

/-!
The private model construction from ../../lean/AdmissibleMask.lean is
specialized here to retain its zero line slopes. The original closure
theorem hides those slopes inside the existential admissibility predicate.
The common mask application follows ../../lean/MaskRows.lean.
-/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper Admissible Finset Fourier
open scoped BigOperators ComplexConjugate

section
variable {p n : ℕ} [NeZero p]
local notation "F" => ZMod p

def ZeroModel (g : (Fin n → F) → F → ℂ) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (P : Law Z) (m : Model p n P),
    g = m.spectrum ∧ ∀ h i, (m.line h i).κ = 0

theorem ZeroModel.admissible {g : (Fin n → F) → F → ℂ} (h : ZeroModel g) :
    IsAdmissible g := by
  obtain ⟨Z,inst,P,m,hm,_⟩ := h
  exact ⟨Z,inst,P,m,hm⟩

namespace MaskProof

private def w (W : F → F → ℝ) (x u : F) := coeff (fun r => (W x r : ℂ)) u

private def B (W : F → F → ℝ) (u : F) : ℝ :=
  ∑ α, ‖coeff (fun x => w W x u) α‖

private theorem B_pos (W : F → F → ℝ) (u : F) : 0 ≤ B W u :=
  sum_nonneg fun _ _ => norm_nonneg _

private theorem w_bound (W : F → F → ℝ) (x u : F) : ‖w W x u‖ ≤ B W u := by
  rw [show w W x u = _ from inversion (fun y => w W y u) x]
  apply (norm_sum_le _ _).trans
  simp [B]

private def phase (W : F → F → ℝ) (x u : F) := w W x u / B W u

private theorem phase_bound (W : F → F → ℝ) (x u : F) : ‖phase W x u‖ ≤ 1 := by
  rw [phase, norm_div, Complex.norm_of_nonneg (B_pos _ _)]
  obtain h | h := (B_pos W u).eq_or_lt
  · simp [← h]
  exact (div_le_one h).mpr (w_bound W x u)

private theorem phase_mul (W : F → F → ℝ) (x u : F) :
    (B W u : ℂ) * phase W x u = w W x u := by
  obtain h | h := (B_pos W u).eq_or_lt
  · have hw := (norm_le_zero_iff.mp ((w_bound W x u).trans h.ge))
    simp [← h, hw]
  exact mul_div_cancel₀ _ (by exact_mod_cast h.ne')

private theorem coeff_translate (f : F → ℂ) (u r : F) :
    coeff (fun y => f (y+u)) r = coeff f r * χ (r*u) := by
  rw [coeff, coeff, expect_mul]
  exact Fintype.expect_equiv (Equiv.addRight u) _ _ (fun y => by
    change _ = f (y+u) * conj (χ (r*(y+u))) * χ (r*u)
    rw [mul_add, χ_add, map_mul, ← mul_assoc, mul_assoc _ (conj _), mul_comm (conj _),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_χ]
    simp)

private theorem masked_sum (W : F → F → ℝ) (x : F) (f : F → ℂ) :
    (∑ r, ((‖coeff f r‖^2 * W x r : ℝ) : ℂ)) =
      ∑ u, w W x u * 𝔼 y, f (y+u) * conj (f y) := by
  have eq (u : F) : (𝔼 y, f (y+u) * conj (f y)) =
      ∑ r, coeff f r * χ (r*u) * conj (coeff f r) := by
    rw [pairing (fun y => f (y+u)) f]
    simp only [coeff_translate]
  simp_rw [eq, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  have he : (W x r : ℂ) = ∑ u, w W x u * χ (r*u) := by
    simpa only [w, mul_comm r] using inversion (fun t => (W x t : ℂ)) r
  rw [Complex.ofReal_mul, he, mul_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  apply sum_congr rfl
  intro u _
  ring

variable {Z : Type} [Fintype Z] {P : Law Z}

private def nextLaw (P : Law Z) (W : F → F → ℝ) (hW : ∑ u, B W u ≤ 1) :
    Law (F × F × Z × Z) where
  μ q := B W q.1 * ((p : ℝ)⁻¹ * (P.μ q.2.2.1 * P.μ q.2.2.2))
  pos q := mul_nonneg (B_pos _ _) (mul_nonneg (by positivity) (mul_nonneg (P.pos _) (P.pos _)))
  mass := by
    simp only [Fintype.sum_prod_type, ← mul_sum, ← sum_mul, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul]
    have h0 : 0 ≤ ∑ z, P.μ z := sum_nonneg fun _ _ => P.pos _
    have h1 := (mul_le_of_le_one_right h0 P.mass).trans P.mass
    have h2 : 0 ≤ ∑ u, B W u := sum_nonneg fun _ _ => B_pos _ _
    rw [mul_left_comm (∑ z, P.μ z) (p : ℝ), ← mul_assoc (p : ℝ)⁻¹, inv_mul_cancel₀ (NeZero.ne _), one_mul]
    exact (mul_le_of_le_one_right h2 h1).trans hW

private def pairValue (W : F → F → ℝ) (x : F) (f : F → Z → ℂ) (q : F × F × Z × Z) :=
  phase W x q.1 * (f (q.2.1 + q.1) q.2.2.1 * conj (f q.2.1 q.2.2.2))

private theorem pair_avg (P : Law Z) (W : F → F → ℝ) (hW : ∑ u, B W u ≤ 1) (x : F)
    (f : F → Z → ℂ) :
    (nextLaw P W hW).avg (pairValue W x f) =
      ∑ u, w W x u * 𝔼 y, P.avg (f (y+u)) * conj (P.avg (f y)) := by
  simp only [nextLaw, Law.avg, pairValue, Fintype.sum_prod_type, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, map_sum, map_mul, Complex.conj_ofReal,
    Fintype.expect_eq_sum_div_card, ZMod.card, div_eq_inv_mul, sum_mul, mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro y _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [← phase_mul W x u]
  ring

private theorem unit_prod {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha

omit [Fintype Z] in
private theorem pair_bound (W : F → F → ℝ) (x : F) {f : F → Z → ℂ}
    (hf : ∀ y z, ‖f y z‖ ≤ 1) (q : F × F × Z × Z) : ‖pairValue W x f q‖ ≤ 1 :=
  unit_prod (phase_bound _ _ _) (unit_prod (hf _ _) (by rw [Complex.norm_conj]; exact hf _ _))

private def nextLine (W : F → F → ℝ) (hW : ∑ u, B W u ≤ 1) (L : F → Line p P) :
    Line p (nextLaw P W hW) where
  κ := 0
  T t x q := (q.1, q.2.1 + (L x).κ*t, (L x).T t (q.2.1 + q.1) q.2.2.1,
    (L x).T t q.2.1 q.2.2.2)
  zero := by
    rintro x ⟨u,y,a,b⟩
    simp [Line.zero]
  add := by
    rintro t v x ⟨u,y,a,b⟩
    simp only [zero_mul, add_zero, add_right_comm y ((L x).κ*v) u, Line.add]
    rw [mul_add, add_assoc]
  preserve := by
    rintro t x ⟨u,y,a,b⟩
    simp only [nextLaw, Line.preserve]
  A x := pairValue W x (L x).A
  D x q := (L x).D (q.2.1 + q.1) q.2.2.1 * conj ((L x).D q.2.1 q.2.2.2)
  hA x := pair_bound _ _ (L x).hA
  hD x _ := unit_prod ((L x).hD _ _) (by rw [Complex.norm_conj]; exact (L x).hD _ _)

theorem closed_zero {c : (Fin (n+1) → F) → F → ℂ} {W : F → F → ℝ}
    (hc : IsAdmissible c)
    (hW : ∑ u, ∑ α, ‖coeff (fun x => coeff (fun r => (W x r : ℂ)) u) α‖ ≤ 1) :
    ZeroModel (masked c W) := by
  obtain ⟨Z, inst, P, m, rfl⟩ := hc
  let m' : Model p n (nextLaw P W hW) := {
    f := fun h x => pairValue W x (m.f (Fin.cons x h))
    bound := fun h x => pair_bound W x (m.bound (Fin.cons x h))
    line := fun h i => nextLine W hW (fun x => m.line (Fin.cons x h) i.succ)
    factor := fun h i t x q => by
      rcases q with ⟨u,y,a,b⟩
      rw [cons_update]
      simp only [pairValue, m.factor, Line.value, nextLine, zero_mul, add_zero, map_mul]
      rw [add_right_comm y _ u]
      ring
  }
  refine ⟨_, inferInstance, nextLaw P W hW, m', ?_, fun _ _ => rfl⟩
  funext h
  unfold masked Model.spectrum
  congr 1
  funext x
  simp only [m', masked_sum]
  exact (pair_avg P W hW x (m.f (Fin.cons x h))).symm

end MaskProof
end

namespace MaskChoice
open MaskRows Mask
variable {p n : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

private theorem density (D : Finset (Fin (n+1) → F)) :
    (𝔼 h : Fin n → F, 𝔼 x, if Fin.cons x h ∈ D then (1:ℝ) else 0) =
      D.card / (p:ℝ)^(n+1) := by
  rw [expect_comm, ← expect_product', univ_product_univ]
  calc
    _ = 𝔼 z, if z ∈ D then (1:ℝ) else 0 :=
      Fintype.expect_equiv (Fin.consEquiv (n := n) (fun _ => F)) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, Nat.cast_pow]
      simp

theorem choose_zero {U : ℝ} (hu : 8 ≤ U) (hp : U^exponent ≤ (p:ℝ))
    {c : (Fin (n+1) → F) → F → ℂ} (hc : IsAdmissible c)
    (D : Finset (Fin (n+1) → F)) (f : (Fin (n+1) → F) → F)
    (hd : (p:ℝ)^(n+1)/(2*U) ≤ (D.card:ℝ))
    (hf : ∀ z ∈ D, 1/U ≤ ‖c z (f z)‖) :
    ∃ (W : F → F → ℝ) (S : Finset (Fin n → F)),
      (∀ x r, 0 ≤ W x r ∧ W x r ≤ 1) ∧
      ZeroModel (masked c W) ∧ b U * (p:ℝ)^n ≤ S.card ∧
      ∀ h ∈ S, retained (X c h) (onGraph (ψ f h) (w c D f h)) W (b U) := by
  have h0 : 0 < U := by linarith
  have hp0 : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ht : 1/(2*U) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hg : 1/U ≤ 1 := by rw [div_le_iff₀ h0]; linarith
  have hd' : 1/(2*U) * (1/U)^2 ≤ 𝔼 h, 𝔼 x, w c D f h x := by
    have hh : 1/(2*U) ≤ 𝔼 h : Fin n → F, 𝔼 x, if Fin.cons x h ∈ D then (1:ℝ) else 0 := by
      rw [density, le_div_iff₀ (by positivity), one_div, inv_mul_eq_div]
      exact hd
    apply (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans
    simp only [expect_mul]
    apply expect_le_expect
    intro h _
    apply expect_le_expect
    intro x _
    unfold w
    split
    · rename_i hx
      rw [one_mul]
      exact pow_le_pow_left₀ (by positivity) (hf _ hx) _
    · rw [zero_mul]
  have hprod (h : Fin n → F) := product hc (Fin.cons 0 h) 0 (ψ f h) (w c D f h)
    (by positivity : 0 ≤ 1/U) (fun x => (weight _ _ _ h x).1)
    (fun t hn => by
      have he : Function.update (Fin.cons 0 h : Fin (n+1) → F) 0 t = Fin.cons t h := by
        funext j
        cases j using Fin.cases <;> simp
      rw [he]
      exact hf _ (by by_contra hd; exact hn (by simp [w,hd])))
  obtain ⟨u,s,S,hW,hS,hr⟩ := common (by positivity) ht (by positivity) hg
    ((budget hu).2.2.1.trans hp) (X c) (ψ f) (w c D f) (row hc)
    (weight c D f) hd' hprod
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, le_div_iff₀ (by positivity)] at hS
  exact ⟨mask s, S, mask_bounds s, MaskProof.closed_zero hc hW, hS, hr⟩

#print axioms choose_zero
end MaskChoice
end Scales.Double.Guard
