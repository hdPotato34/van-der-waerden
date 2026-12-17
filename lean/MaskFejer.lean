import MaskDefs
import Selection

/-! One Fejér factor and the Fourier norm of a common product. -/
noncomputable section
namespace Scales.Upper.Mask
open Finset Fourier Selection
open scoped BigOperators ComplexConjugate
variable {p : ℕ} [NeZero p]
local notation "F" => ZMod p

theorem χ_sum {I : Type} [Fintype I] (f : I → F) :
    χ (∑ i, f i) = ∏ i, χ (f i) := by
  suffices ∀ s : Finset I, χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) from this _
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, χ_add, ih]

theorem χ_avg (t : F) :
    (𝔼 r, χ (r*t)) = if t = 0 then 1 else 0 := by
  rw [Fintype.expect_eq_sum_div_card, Fourier.orthogonality, ZMod.card]
  split <;> simp [NeZero.ne (p : ℂ)]

def phase (z : F × F) (x r : F) (d : Freq 16) :=
  χ ((d.val : F) * (z.1*x + z.2*r))

def factor (z : F × F) (x r : F) : ℝ :=
  ‖𝔼 j : Fin 16, χ ((j.val : F) * (z.1*x + z.2*r))‖^2

omit [NeZero p] in
theorem factor_bounds (z : F × F) (x r : F) :
    0 ≤ factor z x r ∧ factor z x r ≤ 1 := by
  refine ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) ?_⟩
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  exact expect_le univ_nonempty fun _ _ => (norm_χ _).le

theorem factor_fourier (z : F × F) (x r : F) :
    (factor z x r : ℂ) = ∑ d, (weight d : ℂ) * phase z x r d := by
  let u (j : Fin 16) := χ ((j.val : F) * (z.1*x + z.2*r))
  have he (i j : Fin 16) : u i * conj (u j) = phase z x r (gap (i,j)) := by
    simp only [u, phase, gap, conj_χ, ← χ_add, Int.cast_sub, Int.cast_natCast]
    congr 1
    ring
  have hs := fejer_product Complex.ofRealHom (phase z x r) u (fun j => conj (u j)) he
  change ((‖𝔼 j, u j‖^2 : ℝ) : ℂ) = _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul, map_mul, map_sum, map_inv₀, map_natCast]
  simpa only [card_univ, Fintype.card_fin, Complex.ofRealHom_eq_coe, Complex.ofReal_div,
    Complex.ofReal_inv, Complex.ofReal_one, Complex.ofReal_natCast, one_div] using hs

theorem weight_sum : ∑ d : Freq 16, weight d = 1 := by
  have he := fejer (m := 16) (RingHom.id ℝ) (fun _ => (1 : ℝ))
  norm_num [Fintype.card_prod] at he
  exact he.symm

def mask {u : ℕ} (s : Fin u → F × F) (x r : F) := ∏ j, factor (s j) x r

omit [NeZero p] in
theorem mask_bounds {u : ℕ} (s : Fin u → F × F) (x r : F) :
    0 ≤ mask s x r ∧ mask s x r ≤ 1 :=
  ⟨prod_nonneg (fun _ _ => (factor_bounds _ _ _).1), prod_le_one₀
    (fun _ _ => (factor_bounds _ _ _).1) (fun _ _ => (factor_bounds _ _ _).2)⟩

theorem factor_add (z t : F × F) (x r : F) (d : Freq 16) :
    phase (z+t) x r d = phase z x r d * phase t x r d := by
  rw [phase, phase, phase, ← χ_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  ring

def Small (W : F → F → ℝ) :=
  ∑ u, ∑ α, ‖coeff (fun x => coeff (fun r => (W x r : ℂ)) u) α‖ ≤ 1

private theorem small_of_expansion {I : Type} [Fintype I] (W : F → F → ℝ)
    (a b : I → F) (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (he : ∀ x r, (W x r : ℂ) = ∑ i, (v i : ℂ) * χ (a i*x + b i*r)) :
    Small W := by
  have hc (u α : F) : coeff (fun x => coeff (fun r => (W x r : ℂ)) u) α =
      ∑ i, if u = b i ∧ α = a i then (v i : ℂ) else 0 := by
    simp only [coeff, he, sum_mul, expect_sum_comm, expect_mul]
    apply sum_congr rfl
    intro i _
    have hp (x r : F) : (v i : ℂ) * χ (a i*x + b i*r) * conj (χ (u*r)) *
        conj (χ (α*x)) = v i * χ (x*(a i-α)) * χ (r*(b i-u)) := by
      rw [conj_χ, conj_χ, mul_assoc (v i : ℂ) (χ _), mul_assoc (v i : ℂ),
        mul_assoc (v i : ℂ) (χ (x*_)), ← χ_add, ← χ_add, ← χ_add]
      congr 2
      ring
    simp only [hp, ← mul_expect, ← expect_mul, χ_avg, sub_eq_zero]
    by_cases hu : u = b i <;> by_cases ha : α = a i <;>
      simp [hu, ha, Ne.symm]
  unfold Small
  simp only [hc]
  calc
    _ ≤ ∑ u, ∑ α, ∑ i, ‖if u = b i ∧ α = a i then (v i : ℂ) else 0‖ :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => norm_sum_le _ _
    _ = 1 := by
      have hh (u α : F) (i : I) :
          ‖if u = b i ∧ α = a i then (v i : ℂ) else 0‖ =
            if u = b i then (if α = a i then v i else 0) else 0 := by
        by_cases hu : u = b i <;> by_cases ha : α = a i <;>
          simp [hu, ha, hv i]
      simp_rw [hh]
      conv_lhs =>
        arg 2
        ext u
        rw [sum_comm]
      rw [sum_comm]
      rw [← hs]
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single (b i)]
      · simp only [ite_true, sum_ite_eq', mem_univ]
      · intro u _ h
        simp [h]
      · simp

private theorem small_prod {D : Type} [Fintype D] (weight : D → ℝ)
    (hpos : ∀ d, 0 ≤ weight d) (hs : ∑ d, weight d = 1)
    {u : ℕ} (a b : Fin u → D → F) (K : Fin u → F → F → ℝ)
    (he : ∀ j x r, (K j x r : ℂ) =
      ∑ d, (weight d : ℂ) * χ (a j d*x + b j d*r)) :
    Small (fun x r => ∏ j, K j x r) := by
  let A (d : Fin u → D) := ∑ j, a j (d j)
  let B (d : Fin u → D) := ∑ j, b j (d j)
  let v (d : Fin u → D) := ∏ j, weight (d j)
  apply small_of_expansion _ A B v (fun _ => prod_nonneg fun _ _ => hpos _)
  · unfold v
    rw [← Fintype.sum_pow, hs, one_pow]
  intro x r
  simp only [Complex.ofReal_prod, he, Fintype.prod_sum, prod_mul_distrib]
  apply sum_congr rfl
  intro d _
  simp only [A, B, v, Complex.ofReal_prod, sum_mul, ← sum_add_distrib, χ_sum]

theorem small {u : ℕ} (s : Fin u → F × F) : Small (mask s) := by
  refine small_prod (weight (m := 16)) weight_nonneg weight_sum
    (fun j d => (d.val : F) * (s j).1) (fun j d => (d.val : F) * (s j).2)
    (fun j => factor (s j)) ?_
  intro j x r
  rw [factor_fourier]
  simp only [phase, mul_add, mul_assoc]

#print axioms small
end Scales.Upper.Mask
