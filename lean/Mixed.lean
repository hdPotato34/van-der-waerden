import WeightedCube

/-!
# A finite adjoint identity and mixed cubic Fourier sums

We use the uniform complex averages of WeightedCube. The pairing is linear
in the first argument. The operators need no pointwise bounds on the kernel.
-/

noncomputable section
namespace Scales.Upper.Mixed
open Finset WeightedCube
open scoped ComplexConjugate

section Operators

variable {I G : Type} [Fintype I] [Fintype G]

def P (F : I → G → ℂ) (d : I → ℂ) (x : G) : ℂ :=
  avg fun a => d a * F a x

def Pstar (F : I → G → ℂ) (g : G → ℂ) (a : I) : ℂ :=
  avg fun t => g t * conj (F a t)

def pairing (g f : G → ℂ) : ℂ := avg fun t => g t * conj (f t)

/-- The two normalized operators are adjoints. -/
theorem adjoint (F : I → G → ℂ) (g : G → ℂ) (d : I → ℂ) :
    pairing g (P F d) = pairing (Pstar F g) d := by
  calc
    _ = avg (fun t => avg (fun a => g t * conj (F a t) * conj (d a))) := by
      unfold pairing P
      congr 1
      funext t
      rw [avg_conj, ← avg_mul]
      congr 1
      funext a
      rw [map_mul]
      ring
    _ = _ := by
      rw [avg_swap (fun t a => g t * conj (F a t) * conj (d a))]
      unfold pairing Pstar
      congr 1
      funext a
      simp only [avg, ← sum_mul, div_mul_eq_mul_div]

/-- The full complex quadratic form is a nonnegative real. -/
theorem ppstar_pairing (F : I → G → ℂ) (g : G → ℂ) :
    pairing g (P F (Pstar F g)) =
      (((∑ a, ‖Pstar F g a‖^2) / Fintype.card I : ℝ) : ℂ) := by
  rw [adjoint]
  simp only [pairing, avg, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]

theorem ppstar_re (F : I → G → ℂ) (g : G → ℂ) :
    (pairing g (P F (Pstar F g))).re = (∑ a, ‖Pstar F g a‖^2) / Fintype.card I := by
  rw [ppstar_pairing, Complex.ofReal_re]

/-- Reindexing t as x + z writes the kernel as a shift average. -/
theorem ppstar_shift [AddCommGroup G] (F : I → G → ℂ) (g : G → ℂ) (x : G) :
    P F (Pstar F g) x =
      avg fun a => avg fun z => g (x+z) * F a x * conj (F a (x+z)) := by
  let e : G ≃ G := ⟨(x + ·), (· - x), fun z => add_sub_cancel_left _ _,
    fun z => by change x + (z - x) = z; rw [add_comm, sub_add_cancel]⟩
  unfold P
  congr 1
  funext a
  have h : Pstar F g a = avg (fun z => g (x+z) * conj (F a (x+z))) := by
    unfold Pstar avg
    exact congrArg (fun y : ℂ => y / (Fintype.card G : ℂ))
      (Equiv.sum_comp e (fun t => g t * conj (F a t))).symm
  rw [h, mul_comm, ← avg_mul]
  congr 1
  funext z
  ring

end Operators

section Fourier

variable {ι : Type} {S : Finset ι} {a b c u v : ι → ℂ} {γ η : ℝ}

def cubic (S : Finset ι) (a b c u : ι → ℂ) : ℂ :=
  ∑ r ∈ S, a r * b r * conj (c r) * u r

theorem coeff_mass (ha : ∑ r ∈ S, ‖a r‖^2 ≤ 1) (hb : ∑ r ∈ S, ‖b r‖^2 ≤ 1) :
    ∑ r ∈ S, ‖a r‖ * ‖b r‖ ≤ 1 := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun r => ‖a r‖) (fun r => ‖b r‖)
  have hm : (∑ r ∈ S, ‖a r‖^2) * (∑ r ∈ S, ‖b r‖^2) ≤ 1 :=
    (mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _) hb).trans ha
  exact le_of_sq_le_sq ((h.trans hm).trans_eq (one_pow 2).symm) zero_le_one

theorem cubic_bound (ha : ∑ r ∈ S, ‖a r‖^2 ≤ 1) (hb : ∑ r ∈ S, ‖b r‖^2 ≤ 1)
    (hη : 0 ≤ η) (hu : ∀ r ∈ S, ‖c r‖ * ‖u r‖ ≤ η) : ‖cubic S a b c u‖ ≤ η := by
  unfold cubic
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ r ∈ S, (‖a r‖ * ‖b r‖) * η := by
      apply sum_le_sum
      intro r hr
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, mul_assoc (‖a r‖ * ‖b r‖)]
      exact mul_le_mul_of_nonneg_left (hu r hr) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ η := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left hη (coeff_mass ha hb)

/-- The third factor alone controls the tail on the discarded frequencies. -/
theorem tail (ha : ∑ r ∈ S, ‖a r‖^2 ≤ 1) (hb : ∑ r ∈ S, ‖b r‖^2 ≤ 1)
    (hγ : 0 ≤ γ) (hc : ∀ r ∈ S, ‖c r‖ ≤ γ) (hu : ∀ r ∈ S, ‖u r‖ ≤ 1) :
    ‖cubic S a b c u‖ ≤ γ :=
  cubic_bound ha hb hγ fun r hr =>
    (mul_le_of_le_one_right (norm_nonneg _) (hu r hr)).trans (hc r hr)

/-- Freezing all phases simultaneously, with no frequency count in the error. -/
theorem freeze (ha : ∑ r ∈ S, ‖a r‖^2 ≤ 1) (hb : ∑ r ∈ S, ‖b r‖^2 ≤ 1)
    (hc : ∀ r ∈ S, ‖c r‖ ≤ 1) (hη : 0 ≤ η)
    (hu : ∀ r ∈ S, ‖u r‖ ≤ 1) (hv : ∀ r ∈ S, ‖v r‖ ≤ 1)
    (hd : ∀ r ∈ S, ‖u r - v r‖ ≤ η) :
    ‖cubic S a b c u‖ ≤ 1 ∧ ‖cubic S a b c v‖ ≤ 1 ∧
      ‖cubic S a b c u - cubic S a b c v‖ ≤ η := by
  refine ⟨tail ha hb zero_le_one hc hu, tail ha hb zero_le_one hc hv, ?_⟩
  have he : cubic S a b c u - cubic S a b c v = cubic S a b c (fun r => u r - v r) := by
    simp only [cubic, ← sum_sub_distrib, mul_sub]
  rw [he]
  exact cubic_bound ha hb hη fun r hr =>
    (mul_le_of_le_one_left (norm_nonneg _) (hc r hr)).trans (hd r hr)

/-- Drop a small tail and freeze the remaining phases in a single estimate. -/
theorem truncate_freeze (ha : ∑ r ∈ S, ‖a r‖^2 ≤ 1) (hb : ∑ r ∈ S, ‖b r‖^2 ≤ 1)
    (hc : ∀ r ∈ S, ‖c r‖ ≤ 1) (hη : 0 ≤ η)
    (hu : ∀ r ∈ S, ‖u r‖ ≤ 1)
    (hd : ∀ r ∈ S, γ ≤ ‖c r‖ → ‖u r - v r‖ ≤ η) :
    ‖cubic S a b c u - cubic (S.filter fun r => γ ≤ ‖c r‖) a b c v‖ ≤ max γ η := by
  let V := fun r => if γ ≤ ‖c r‖ then v r else 0
  have he : cubic S a b c u - cubic (S.filter fun r => γ ≤ ‖c r‖) a b c v =
      cubic S a b c (fun r => u r - V r) := by
    simp only [cubic, V, sum_filter, ← sum_sub_distrib, mul_sub, mul_ite, mul_zero]
  rw [he]
  apply cubic_bound ha hb (le_max_of_le_right hη)
  intro r hr
  unfold V
  split
  next h =>
    exact ((mul_le_of_le_one_left (norm_nonneg _) (hc r hr)).trans (hd r hr h)).trans
      (le_max_right _ _)
  next h =>
    rw [sub_zero]
    exact ((mul_le_of_le_one_right (norm_nonneg _) (hu r hr)).trans
      (le_of_not_ge h)).trans (le_max_left _ _)

end Fourier

#print axioms adjoint
#print axioms ppstar_shift
#print axioms ppstar_pairing
#print axioms ppstar_re
#print axioms coeff_mass
#print axioms cubic_bound
#print axioms tail
#print axioms freeze
#print axioms truncate_freeze

end Scales.Upper.Mixed
