import DGuardProduct

/-! Short guards for one row. The retained pairs satisfy both the difference
statement and the affine statement on every modular progression. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper LocalAffine BohrGeometry CommonIncrements Finset
open scoped Classical BigOperators

variable {p H : ℕ} [Fact p.Prime] {b : ℝ} {X A : Row p}
local notation "F" => ZMod p

theorem short_row (hx : Mask.Row X) (ha : Mask.Row A) (hle : A ≤ X)
    (hb : 0 < b) (hm : b ≤ mass A) (he : Mask.D8 X ≤ (1/2^100)*Mask.R8 A)
    (hh : 1 ≤ H) (hh' : 2 / (b^16/4) ≤ (2:ℝ)^H) :
    ∃ (S : Finset F) (W : Finset (Pt p)) (φ : F → F),
      S.card ≤ length H ∧ (∀ r ∈ S, level (b^16/4) H ≤ ‖spec (col X) r‖) ∧
      b^16 * p / 8 ≤ ∑ x ∈ W, A x.1 x.2 ∧ (∀ x ∈ W, 0 < A x.1 x.2) ∧
      AdditiveOn (ball S (radius H)) φ ∧ Agrees W Prod.fst Prod.snd (ball S (radius H)) φ ∧
      ∀ u v : F, ∀ l : ℕ, 2 ≤ l → Arc S (radius H/l) v →
        ∃ a d : F, ∀ x ∈ W, ∀ j : ℕ, j < l → x.1 = u+v*j → x.2 = a+d*x.1 := by
  let β := b^16/4
  have hβ : 0 < β := by unfold β; positivity
  have hβ' : 4*β ≤ mass A^16 := by
    unfold β
    rw [show 4 * (b^16/4) = b^16 by ring]
    exact pow_le_pow_left₀ hb.le hm _
  obtain ⟨E,B,C,D,Φ,hE,hB,hC,hD,mE,mB,mC,mD,hEA,hb',hd',hp⟩ :=
    independent_pairs ha hx hle he hβ hβ'
  obtain ⟨S,hs,hf,B',ho,h1,h2⟩ :=
    common_smooth hx hE hB hC hD mE mB mC mD hb' hd' hβ hh hh'
  obtain ⟨V,φ,hV,hφ,hg⟩ := pexider
    (pair_law hE hB (hβ.trans_le mE) (hβ.trans_le mB))
    (pair_law hC hD (hβ.trans_le mC) (hβ.trans_le mD)) hp ho h1 h2
  obtain ⟨W,hW,hw,hw'⟩ := slice_pair hE hB (hβ.trans_le mE) (hβ.trans_le mB) hV hg
  have hpos := prime_pos (p := p)
  refine ⟨S,W,φ,hs,hf,?_,?_,hφ,hw',?_⟩
  · have hmass : β/2 ≤ ∑ x ∈ W, atom E x := (div_le_div_of_nonneg_right mE
      (by norm_num : (0:ℝ) ≤ 2)).trans hW
    simp only [atom,div_eq_mul_inv,← sum_mul] at hmass
    rw [← div_eq_mul_inv _ (p:ℝ),le_div_iff₀ hpos] at hmass
    refine le_trans ?_ (sum_le_sum (s := W) fun x _ => hEA x.1 x.2)
    apply le_trans _ hmass
    unfold β
    exact le_of_eq (by ring)
  · intro x hg'
    exact lt_of_lt_of_le (by have hx := (lt_div_iff₀ hpos).mp (hw x hg'); simpa using hx : 0 < E x.1 x.2) (hEA _ _)
  · intro u v l hl hv
    exact progression hφ hw' u v hl fun _ hj => arc_iff.mpr
      (multiples (by unfold radius; positivity) hv hj)

#print axioms short_row

end Scales.Double.Guard
