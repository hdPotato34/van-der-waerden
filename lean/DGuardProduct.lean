import DGuardChoose
import DGuardSpectrum

/-! From the four conditional weights to the two normalized pair laws. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper LocalAffine BohrGeometry CommonIncrements Finset
open scoped Classical BigOperators

variable {p H : ℕ} [Fact p.Prime] {β : ℝ} {X A B C D : Row p}
local notation "F" => ZMod p

theorem factor_lower {a b c d : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) (h : β ≤ a*b*(c*d)) :
    β ≤ a ∧ β ≤ b ∧ β ≤ c ∧ β ≤ d := by
  have h1 : β ≤ a*b := h.trans (mul_le_of_le_one_right (mul_nonneg ha.1 hb.1)
    ((mul_le_of_le_one_right hc.1 hd.2).trans hc.2))
  have h2 : β ≤ c*d := h.trans (mul_le_of_le_one_left (mul_nonneg hc.1 hd.1)
    ((mul_le_of_le_one_right ha.1 hb.2).trans ha.2))
  exact ⟨h1.trans (mul_le_of_le_one_right ha.1 hb.2),h1.trans (mul_le_of_le_one_left hb.1 ha.2),
    h2.trans (mul_le_of_le_one_right hc.1 hd.2),h2.trans (mul_le_of_le_one_left hd.1 hc.2)⟩

theorem independent_pairs (ha : Mask.Row A) (hx : Mask.Row X) (hle : A ≤ X)
    (h : Mask.D8 X ≤ (1/2^100)*Mask.R8 A) (hb : 0 < β) (hm : 4*β ≤ mass A^16) :
    ∃ (W B C D : Row p) (Φ : F → F),
      Mask.Row W ∧ Mask.Row B ∧ Mask.Row C ∧ Mask.Row D ∧
      β ≤ mass W ∧ β ≤ mass B ∧ β ≤ mass C ∧ β ≤ mass D ∧ W ≤ A ∧
      (∃ u, col B = paired (col X) u) ∧ (∃ u, col D = paired (col X) u) ∧
      1-1/2^80 ≤ avg (normPair C D) (fun v =>
        avg (normPair W B) (Fit absc ordn absc ordn Φ v)) := by
  obtain ⟨z,φ,hz,hg⟩ := choose_data ha hx hle h hb hm
  let W := tilt A X z.2.1
  let B := tilt X X z.2.2.1
  let C := tilt X X z.2.2.2
  let D := tilt X X (last z)
  let Φ := fun s => φ (s+sx z.1)-sy z.1
  have hw : Mask.Row W := tilt_row ha hx _
  have hb' : Mask.Row B := tilt_row hx hx _
  have hc : Mask.Row C := tilt_row hx hx _
  have hd : Mask.Row D := tilt_row hx hx _
  obtain ⟨h1,h2,h3,h4⟩ := factor_lower (mass_bounds hw) (mass_bounds hb')
    (mass_bounds hc) (mass_bounds hd) hz
  refine ⟨W,B,C,D,Φ,hw,hb',hc,hd,h1,h2,h3,h4,tilt_le ha hx _,
    ⟨_,col_tilt _ _⟩,⟨_,col_tilt _ _⟩,?_⟩
  have he (u v : Duo p) : test (ty ((u,v),z.1) = φ (tx ((u,v),z.1))) =
      Fit absc ordn absc ordn Φ v u := by
    simp only [Fit,Φ,tx,ty,sx,sy,eq_sub_iff_add_eq]
  apply (le_div_iff₀ (hb.trans_le hz)).mpr hg |>.trans
  apply le_of_eq
  simp only [weight,avg,div_eq_mul_inv,sum_mul,mul_sum,he]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  change both W B u * both C D v * _ * (mass W*mass B*(mass C*mass D))⁻¹ = _
  simp only [normPair,div_eq_mul_inv,mul_inv]
  ring

/-- Discard zero-weight points and fix the second member of the first
pair. The surviving first points retain at least half its mass. -/
theorem slice_pair (ha : Mask.Row A) (hb : Mask.Row B)
    (ma : 0 < mass A) (mb : 0 < mass B)
    {W : Finset (Duo p)} {Z : Finset F} {φ : F → F}
    (hw : 1/2 ≤ ∑ z ∈ W, normPair A B z) (hg : Agrees W absc ordn Z φ) :
    ∃ S : Finset (Pt p), mass A / 2 ≤ ∑ x ∈ S, atom A x ∧
      (∀ x ∈ S, 0 < atom A x) ∧ Agrees S Prod.fst Prod.snd Z φ := by
  have he : mass A / 2 * ∑ x, atom B x ≤ ∑ z ∈ W, atom A z.1 * atom B z.2 := by
    simp only [normPair,div_eq_mul_inv,← sum_mul] at hw
    rw [← div_eq_mul_inv _ (mass A*mass B),le_div_iff₀ (mul_pos ma mb)] at hw
    refine le_trans (le_of_eq ?_) hw
    change mass A/2 * mass B = _
    ring
  obtain ⟨S,u,hS,hu⟩ := slice _ _ (atom_nn ha) (atom_nn hb) mb W he
  exact ⟨S,hS,fun _ h => (hu _ h).1,
    cancel (t' := Prod.fst) (f' := Prod.snd) hg u (fun _ h => (hu _ h).2)⟩

#print axioms independent_pairs
end Scales.Double.Guard
