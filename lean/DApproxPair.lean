import DApproxMix

/-! Two uniform points in the same root progression have uniform
marginals on the entire interval when the part is weighted by length. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

variable (C : Cover N v V)

def pair (f : Fin N → Fin N → ℝ) :=
  combine C fun i => 𝔼 k, 𝔼 j, f (C.equiv ⟨i,j⟩) (C.equiv ⟨i,k⟩)

theorem pair_mono {f g : Fin N → Fin N → ℝ}
    (h : ∀ i j k, f (C.equiv ⟨i,j⟩) (C.equiv ⟨i,k⟩) ≤
      g (C.equiv ⟨i,j⟩) (C.equiv ⟨i,k⟩)) : pair C f ≤ pair C g :=
  combine_mono C fun i => expect_le_expect fun k _ => expect_le_expect fun j _ => h i j k

theorem pair_add (f g : Fin N → Fin N → ℝ) :
    pair C (fun x z => f x z + g x z) = pair C f + pair C g := by
  simp only [pair,expect_add_distrib,combine_add]

theorem pair_left (hV : 0 < V) (f : Fin N → ℝ) :
    pair C (fun x _ => f x) = 𝔼 x, f x := by
  rw [combine_eq C f]
  apply combine_congr
  intro i
  have : NeZero (C.len i) := ⟨(hV.trans_le (C.lo i)).ne'⟩
  exact Fintype.expect_const _

theorem pair_right (hV : 0 < V) (f : Fin N → ℝ) :
    pair C (fun _ z => f z) = 𝔼 z, f z := by
  rw [combine_eq C f]
  apply combine_congr
  intro i
  have : NeZero (C.len i) := ⟨(hV.trans_le (C.lo i)).ne'⟩
  exact expect_congr rfl fun _ _ => Fintype.expect_const _

theorem restrict_mean [NeZero N] [NeZero p] (hN : N ≤ p) {R α : ℝ}
    (hp : (p:ℝ) ≤ R*N) (ha : 0 ≤ α)
    (f : F → ℝ) (hn : ∀ x, 0 ≤ f x) (h : (𝔼 x, f x) ≤ α) :
    (𝔼 x : Fin N, f (x.val:F)) ≤ R*α := by
  let e : Fin N → F := fun x => x.val
  have hinj : Function.Injective e := by
    intro x y hx
    have he := congrArg ZMod.val hx
    unfold e at he
    rw [ZMod.val_natCast_of_lt (x.isLt.trans_le hN),
      ZMod.val_natCast_of_lt (y.isLt.trans_le hN)] at he
    exact Fin.ext he
  have hs : (∑ x, f (e x)) ≤ ∑ y, f y := by
    rw [← sum_image hinj.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hn y)
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _))] at h
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,
    div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _))]
  exact hs.trans (h.trans ((mul_le_mul_of_nonneg_left hp ha).trans_eq (by ring)))

end Scales.Double.Approx
