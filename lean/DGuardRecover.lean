import DGuardParams

/-! Recovering two large frequencies of the unrestricted projection
from each large frequency of a paired row. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper Fourier LocalAffine BohrGeometry Finset
open scoped Classical BigOperators ComplexConjugate Real

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

def square (x : F → ℝ) (z : F) := 𝔼 a, x a * x (z-a)
def paired (x : F → ℝ) (d a : F) := x a * square x (a+d)
def spec (x : F → ℝ) := coeff (fun a => (x a : ℂ))

theorem square_expand (x : F → ℝ) (z : F) :
    (square x z : ℂ) = ∑ r, spec x r * spec x r * χ (r*z) := by
  let f := fun a => (x a : ℂ)
  have he (a) : f (z-a) = ∑ r, spec x r * χ (r*(z-a)) := inversion f _
  rw [square,Complex.ofReal_expect]
  simp only [Complex.ofReal_mul]
  change (𝔼 a, f a * f (z-a)) = _
  simp_rw [he,mul_sum,expect_sum_comm]
  refine sum_congr rfl fun r _ => ?_
  change _ = coeff f r * spec x r * χ (r*z)
  rw [coeff,expect_mul,expect_mul]
  refine expect_congr rfl fun a _ => ?_
  rw [conj_χ,show r*(z-a) = -(r*a)+r*z by ring,χ_add]
  ring

theorem paired_expand (x : F → ℝ) (d r : F) :
    spec (paired x d) r =
      ∑ s, spec x (r-s) * spec x s * spec x s * χ (s*d) := by
  rw [spec,coeff]
  simp only [paired,Complex.ofReal_mul,square_expand,mul_sum,sum_mul,expect_sum_comm]
  refine sum_congr rfl fun s _ => ?_
  conv_rhs => lhs; lhs; lhs; unfold spec coeff
  rw [expect_mul,expect_mul,expect_mul]
  refine expect_congr rfl fun a _ => ?_
  rw [conj_χ,conj_χ,show -((r-s)*a) = -(r*a)+s*a by ring,mul_add s,χ_add,χ_add]
  ring

theorem recover_pair {x : F → ℝ} (hx : ∀ a, 0 ≤ x a ∧ x a ≤ 1)
    {r d : F} {ω : ℝ} (hω : 0 < ω) (hr : 4*ω ≤ ‖spec (paired x d) r‖) :
    ∃ s, ω ≤ ‖spec x (r-s)‖ ∧ ω ≤ ‖spec x s‖ := by
  by_contra! hn
  have hm : ∑ s, ‖spec x s‖^2 ≤ 1 := mass fun a => by
    rw [Complex.norm_of_nonneg (hx a).1]; exact (hx a).2
  have hm' : ∑ s, ‖spec x (r-s)‖^2 ≤ 1 :=
    le_trans (le_of_eq (Equiv.sum_comp (Equiv.subLeft r) (fun s => ‖spec x s‖^2))) hm
  have hm2 : ∑ s, ‖spec x (r-s)‖ * ‖spec x s‖ ≤ 1 :=
    Mixed.coeff_mass (a := fun s => spec x (r-s)) hm' hm
  rw [paired_expand] at hr
  have hh : 4*ω ≤ ω * 1 + ω * 1 := by
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hm hω.le)
      (mul_le_mul_of_nonneg_left hm2 hω.le))
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply le_trans (hr.trans (norm_sum_le _ _))
    refine sum_le_sum fun s _ => ?_
    simp only [norm_mul,norm_χ,mul_one]
    by_cases h : ω ≤ ‖spec x (r-s)‖
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [mul_comm ω]
      exact mul_le_mul_of_nonneg_left (hn s h).le (by positivity)
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [mul_assoc,sq]
      exact mul_le_mul_of_nonneg_right (not_le.mp h).le (by positivity)
  linarith

theorem recover {x : F → ℝ} (hx : ∀ a, 0 ≤ x a ∧ x a ≤ 1)
    {Λ : Finset F} {ω : ℝ} (hω : 0 < ω)
    (hr : ∀ r ∈ Λ, ∃ d, 4*ω ≤ ‖spec (paired x d) r‖) :
    ∃ S : Finset F, S.card ≤ 2*Λ.card ∧ (∀ r ∈ S, ω ≤ ‖spec x r‖) ∧
      ∀ r ∈ Λ, ∃ u ∈ S, ∃ v ∈ S, r = u+v := by
  have hh : ∀ r, ∃ s, r ∈ Λ → ω ≤ ‖spec x (r-s)‖ ∧ ω ≤ ‖spec x s‖ := by
    intro r
    by_cases h : r ∈ Λ
    · obtain ⟨_,hd⟩ := hr r h
      obtain ⟨s,hs⟩ := recover_pair hx hω hd
      exact ⟨s,fun _ => hs⟩
    · exact ⟨0,fun hm => (h hm).elim⟩
  choose f hf using hh
  let S := Λ.image (fun r => r - f r) ∪ Λ.image f
  refine ⟨S,(card_union_le _ _).trans ((Nat.add_le_add card_image_le
    card_image_le).trans_eq (two_mul _).symm),?_,?_⟩
  · intro r h
    rcases mem_union.mp h with h|h <;> obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    · exact (hf a ha).1
    · exact (hf a ha).2
  · intro r h
    exact ⟨r-f r,mem_union_left _ (mem_image_of_mem _ h),f r,
      mem_union_right _ (mem_image_of_mem _ h),(sub_add_cancel _ _).symm⟩

end Scales.Double.Guard
