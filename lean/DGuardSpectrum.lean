import DGuardRow
import DEntBiased

/-! Both paired distributions admit the same small Bohr shifts, certified
by large Fourier coefficients of the original unrestricted projection. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper LocalAffine BohrGeometry Fourier Finset
open scoped Classical BigOperators Real

variable {p H : ℕ} [Fact p.Prime] {β : ℝ} {X A B C D : Row p}
local notation "F" => ZMod p

def level (β : ℝ) (H : ℕ) := β / (2:ℝ)^(8*H+100) / 4

theorem shift_phase {S Λ : Finset F} (hh : 1 ≤ H) (hl : Λ.card ≤ length H)
    (hm : ∀ r ∈ Λ, ∃ u ∈ S, ∃ v ∈ S, r = u+v)
    {d : F} (hd : d ∈ ball S (width H)) :
    ∀ r ∈ Λ, ‖χ (r*d) - 1‖ ≤ 8 / ((2:ℝ)^(8*H+100) * (1+Λ.card)) := by
  intro r hr
  obtain ⟨u,hu,v,hv,rfl⟩ := hm r hr
  have hs (a) (ha : a ∈ S) : ‖χ (a*d) - 1‖ ≤ 8 * width H := by
    obtain ⟨j,hj⟩ := arc_iff.mp hd a ha
    apply (phase_bound _ j).trans
    exact mul_le_mul (by linarith [Real.pi_le_four]) hj (abs_nonneg _) (by norm_num)
  rw [add_mul,χ_add]
  calc
    _ = ‖χ (u*d) * (χ (v*d) - 1) + (χ (u*d) - 1)‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul,norm_χ,one_mul]
      have hw := width_small hh hl
      rw [show (8:ℝ) / ((2:ℝ)^(8*H+100) * (1+Λ.card)) =
          8 * (1/((2:ℝ)^(8*H+100) * (1+Λ.card))) by ring]
      linarith [hs u hu,hs v hv]

theorem common_smooth (hx : Mask.Row X) (ha : Mask.Row A) (hb : Mask.Row B)
    (hc : Mask.Row C) (hd : Mask.Row D) (ma : β ≤ mass A) (mb : β ≤ mass B)
    (mc : β ≤ mass C) (md : β ≤ mass D)
    (hB : ∃ u, col B = paired (col X) u) (hD : ∃ u, col D = paired (col X) u)
    (hβ : 0 < β) (hh : 1 ≤ H) (hh' : 2/β ≤ (2:ℝ)^H) :
    ∃ S : Finset F, S.card ≤ length H ∧ (∀ r ∈ S, level β H ≤ ‖spec (col X) r‖) ∧
      ∃ W, Overlap W (ball S (radius H)) ∧
        (∀ d ∈ W, Smooth absc (normPair A B) d) ∧
        (∀ d ∈ W, Smooth absc (normPair C D) d) := by
  obtain ⟨L,hL,h1,hs⟩ := Entropy.biased (unit_col ha ma) (unit_col hb mb) hβ hh hh'
  obtain ⟨K,hK,h2,ht⟩ := Entropy.biased (unit_col hc mc) (unit_col hd md) hβ hh hh'
  have he : 2*(L ∪ K).card ≤ length H := by
    refine (Nat.mul_le_mul_left 2 ((card_union_le _ _).trans (Nat.add_le_add hL hK))).trans_eq ?_
    unfold length
    ring
  have hr : ∀ r ∈ L ∪ K, ∃ u, 4*level β H ≤ ‖spec (paired (col X) u) r‖ := by
    intro r hr
    rw [level,show 4 * (β / (2:ℝ)^(8*H+100) / 4) = β / (2:ℝ)^(8*H+100) by ring]
    rcases mem_union.mp hr with hr|hr
    · obtain ⟨u,hu⟩ := hB
      exact ⟨u,by rw [← hu]; exact h1 _ hr⟩
    · obtain ⟨u,hu⟩ := hD
      exact ⟨u,by rw [← hu]; exact h2 _ hr⟩
  obtain ⟨S,hS,hf,hm⟩ := recover (col_bounds hx) (by unfold level; positivity) hr
  obtain ⟨W,hw,ho⟩ := short_overlap hh (hS.trans he)
  have hL' : L.card ≤ length H := by unfold length; exact hL.trans (Nat.mul_le_mul_right _ (by decide))
  have hK' : K.card ≤ length H := by unfold length; exact hK.trans (Nat.mul_le_mul_right _ (by decide))
  exact ⟨S,hS.trans he,hf,W,ho,
    fun d h => smooth_pair _ _ _ (hs d
      (shift_phase hh hL' (fun r hr => hm r (mem_union_left _ hr)) (hw h))),
    fun d h => smooth_pair _ _ _ (ht d
      (shift_phase hh hK' (fun r hr => hm r (mem_union_right _ hr)) (hw h)))⟩

#print axioms common_smooth
end Scales.Double.Guard
