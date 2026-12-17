import DGuardPair

/-! Choosing conditioning data with large pair masses and a small error. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper TargetBohr CommonIncrements Finset
open scoped Classical BigOperators

set_option maxRecDepth 4096 in
theorem select_data {J : Type} [Fintype J] (w M S : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw' : ∑ j, w j ≤ 1)
    {β : ℝ} (hb : 0 < β) (hm : 4*β ≤ ∑ j, w j * M j)
    (hs : ∀ j, S j ≤ M j)
    (he : (1 - 1/2^100) * (∑ j, w j * M j) ≤ ∑ j, w j * S j) :
    ∃ j, β ≤ M j ∧ (1 - 1/2^80)*M j ≤ S j := by
  by_contra! hn
  have hp (j) : S j ≤ (1-1/2^80)*M j + β/2^80 := by
    by_cases h : β ≤ M j
    · exact (hn j h).le.trans (le_add_of_nonneg_right (by positivity))
    · linarith only [h,hs j]
  have hh := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (hp j) (hw j)
  simp only [mul_add,mul_left_comm (w _) (1-1/2^80:ℝ),sum_add_distrib,
    ← mul_sum,← sum_mul] at hh
  have h1 := mul_le_mul_of_nonneg_right hw' (show 0 ≤ β/2^80 by positivity)
  linarith only [h1,hm,he,hh,hb]

variable {p : ℕ} [Fact p.Prime] {A X : Row p} {β : ℝ}
local notation "F" => ZMod p

def weight (A X : Row p) (f : Eight p → ℝ) (z : Data p) :=
  ∑ v, ∑ u, firstPair A X z u * secondPair X z v * f ((u,v),z.1)

def productMass (A X : Row p) (z : Data p) :=
  mass (tilt A X z.2.1) * mass (tilt X X z.2.2.1) *
    (mass (tilt X X z.2.2.2) * mass (tilt X X (last z)))

theorem weight_one (A X : Row p) (z : Data p) :
    weight A X (fun _ => 1) z = productMass A X z := by
  simp only [weight,mul_one,← sum_mul,← mul_sum,firstPair,secondPair,both_sum,productMass]

theorem weight_le (ha : Mask.Row A) (hx : Mask.Row X) (φ : F → F) (z : Data p) :
    weight A X (fun v => test (ty v = φ (tx v))) z ≤ productMass A X z := by
  rw [← weight_one]
  refine sum_le_sum fun v _ => sum_le_sum fun u _ => ?_
  rw [mul_one]
  apply mul_le_of_le_one_right _ (test_bounds _).2
  have hn := fun d => atom_nn (tilt_row hx hx d)
  exact mul_nonneg (mul_nonneg (atom_nn (tilt_row ha hx _) _) (hn _ _))
    (mul_nonneg (hn _ _) (hn _ _))

theorem mass_pairing (A X : Row p) :
    (p:ℝ)*total A X = ∑ z, base X z * productMass A X z := by
  have hh : integral A X (fun _ => 1) = total A X := by
    rw [total_proj]; simp [integral]
  rw [← hh,pairing]
  exact sum_congr rfl fun z _ => congrArg (base X z * ·) (weight_one A X z)

theorem choose_data (ha : Mask.Row A) (hx : Mask.Row X) (hle : A ≤ X)
    (h : Mask.D8 X ≤ (1/2^100)*Mask.R8 A)
    (hb : 0 < β) (hm : 4*β ≤ mass A^16) :
    ∃ (z : Data p) (φ : F → F), β ≤ productMass A X z ∧
      (1-1/2^80) * productMass A X z ≤
        weight A X (fun v => test (ty v = φ (tx v))) z := by
  obtain ⟨φ,hφ⟩ := predict hx A
  have hp := prime_pos (p := p)
  have hw (z : Data p) : 0 ≤ base X z := div_nonneg (quad_nn hx hx _) (by positivity)
  have ht : 4*β ≤ ∑ z, base X z * productMass A X z := by
    rw [← mass_pairing]
    exact hm.trans ((total_lower A).trans (mul_le_mul_of_nonneg_left
      (count_mono ha ha le_rfl hle _) hp.le))
  have he : (1-1/2^100)*(∑ z, base X z * productMass A X z) ≤
      ∑ z, base X z * weight A X (fun v => test (ty v = φ (tx v))) z := by
    unfold weight
    rw [← mass_pairing,← pairing A X (fun v => test (ty v = φ (tx v))),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_trans (by linarith only [errors_le ha hx hle h]) hφ) hp.le
  obtain ⟨z,hz,hg⟩ := select_data _ _ _ hw (base_sum hx) hb ht (weight_le ha hx φ) he
  exact ⟨z,φ,hz,hg⟩

end Scales.Double.Guard
