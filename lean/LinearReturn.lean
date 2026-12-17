import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Linear returns on an integer interval. Choosing the smallest gap
gives a spacing bound valid inside every fibre of an integer-valued map.
This avoids choosing a residue class and rounding its length. -/

namespace Scales.Upper.Weyl
open Finset

private theorem spacing (S : Finset ℤ) (hne : S.Nonempty) (d : ℝ)
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → d ≤ (y : ℝ) - x) :
    ∃ x ∈ S, ∃ y ∈ S, (S.card : ℝ)*d ≤ (y : ℝ) - x + d := by
  induction S using Finset.induction_on_max with
  | empty => simp at hne
  | insert a S ha ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, by simp, a, by simp, by simp⟩
    have hsub : S ⊆ insert a S := subset_insert _ _
    have hnot : a ∉ S := fun hh => (ha a hh).false
    obtain ⟨x,hx,y,hy,hxy⟩ := ih hs (fun i hi j hj => h _ (hsub hi) _ (hsub hj))
    refine ⟨x, hsub hx, a, mem_insert_self _ _, ?_⟩
    rw [card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
    linarith only [hxy, h _ (hsub hy) a (mem_insert_self _ _) (ha y hy)]

private theorem closest (S : Finset ℤ) (hS : 1 < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x < y ∧
      ∀ u ∈ S, ∀ v ∈ S, u < v → (y : ℝ) - x ≤ (v : ℝ) - u := by
  let T := (S ×ˢ S).filter (fun z => z.1 < z.2)
  have hT : T.Nonempty := by
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hS
    rcases hxy.lt_or_gt with h | h
    · exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩⟩
    · exact ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,h⟩⟩
  obtain ⟨⟨x,y⟩,hp,hm⟩ := T.exists_min_image (fun z => (z.2 : ℝ) - z.1) hT
  obtain ⟨hs,hl⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  exact ⟨x,hx,y,hy,hl,fun u hu v hv huv =>
    hm (u,v) (mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,huv⟩)⟩

private theorem count_labels {S : Finset ℤ} (hs : S.Nonempty) (f : ℤ → ℤ)
    {M d t ε : ℝ} (ht : 0 ≤ t) (hd : 0 < d)
    (hspan : ∀ x ∈ S, ∀ y ∈ S, |(x : ℝ) - y| ≤ M)
    (hgap : ∀ x ∈ S, ∀ y ∈ S, x < y → d ≤ (y : ℝ) - x)
    (he : d*ε ≤ 1/2) (ht' : t ≤ 2*ε)
    (hupper : ∀ x ∈ S, ∀ y ∈ S, |(f x : ℝ) - f y| ≤ t*|(x : ℝ)-y| + d*(2*ε))
    (hlower : ∀ x ∈ S, ∀ y ∈ S, f x = f y → t*|(x : ℝ)-y| ≤ d*(2*ε)) :
    (S.card : ℝ)*t ≤ (t*M + 2)*(4*ε) := by
  have hlabels : ((S.image f).card : ℝ) ≤ t*M + 2 := by
    obtain ⟨a,ha,b,hb,hcount⟩ := spacing _ (hs.image f) 1
      (fun x _ y _ h => by exact_mod_cast (show (1 : ℤ) ≤ y-x by omega))
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have h1 := (le_abs_self _).trans (hupper y hy x hx)
    have h2 := mul_le_mul_of_nonneg_left (hspan y hy x hx) ht
    linarith only [hcount,h1,h2,he]
  have hf (a : ℤ) (ha : a ∈ S.image f) :
      ((S.filter (fun x => f x = a)).card : ℝ)*t ≤ 4*ε := by
    obtain ⟨x,hx,y,hy,hcount⟩ := spacing _ (fiber_nonempty_iff_mem_image.mpr ha) d
      (fun x hx y hy => hgap _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1)
    obtain ⟨hx,hfx⟩ := mem_filter.mp hx
    obtain ⟨hy,hfy⟩ := mem_filter.mp hy
    have h1 := (mul_le_mul_of_nonneg_left (le_abs_self _) ht).trans
      (hlower y hy x hx (hfy.trans hfx.symm))
    apply le_of_mul_le_mul_right _ hd
    linarith only [mul_le_mul_of_nonneg_left hcount ht,h1,mul_le_mul_of_nonneg_left ht' hd.le]
  calc
    _ = ∑ a ∈ S.image f, ((S.filter (fun x => f x = a)).card : ℝ)*t := by
      rw [← sum_mul, ← Nat.cast_sum, ← card_eq_sum_card_image]
    _ ≤ ∑ _a ∈ S.image f, 4*ε := sum_le_sum hf
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hlabels (by linarith)

/-- A dense set of near-integral values of a linear phase on an integer
interval forces an accurate return at the minimum positive gap. -/
theorem linear_return {M θ α ε : ℝ} (S : Finset ℤ)
    (hα : 0 < α) (hM : 4 ≤ α*M) (he : ε ≤ α/16)
    (hcard : α*M ≤ (S.card : ℝ))
    (hspan : ∀ x ∈ S, ∀ y ∈ S, |(x : ℝ) - y| ≤ M)
    (hhit : ∀ x ∈ S, ∃ b : ℤ, |θ*x - b| ≤ ε) :
    ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ 2/α ∧ ∃ a : ℤ, |(d : ℝ)*θ - a| ≤ 16*ε/(α*M) := by
  have hs : 1 < S.card := by exact_mod_cast (show (1:ℝ) < S.card by linarith)
  obtain ⟨x,hx,y,hy,hxy,hgap⟩ := closest S hs
  let d := (y-x).toNat
  have hde : (d : ℝ) = y - (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ y-x)
  have hd : 1 ≤ d := by unfold d; omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← hde] at hgap
  have hd' : (d : ℝ) ≤ 2/α := by
    obtain ⟨u,hu,v,hv,hc⟩ := spacing S ⟨x,hx⟩ _ hgap
    have hb : (v : ℝ) - u ≤ M := (le_abs_self _).trans (hspan v hv u hu)
    have hm : 0 < M := pos_of_mul_pos_right (by linarith : 0 < α*M) hα.le
    rw [le_div_iff₀ hα]
    apply le_of_mul_le_mul_right _ hm
    linarith only [hc,hb,mul_le_mul_of_nonneg_right hcard hd0.le,
      mul_le_mul_of_nonneg_right hM hd0.le]
  choose! b hb using hhit
  let a := b y - b x
  let t := |(d : ℝ)*θ - a|
  have ht : 0 ≤ t := abs_nonneg _
  have herr (u : ℤ) (hu : u ∈ S) (v : ℤ) (hv : v ∈ S) :
      |(θ*u - b u) - (θ*v - b v)| ≤ 2*ε :=
    (abs_sub _ _).trans ((add_le_add (hb _ hu) (hb _ hv)).trans_eq (two_mul ε).symm)
  have ht' : t ≤ 2*ε := by
    unfold t a
    rw [hde, Int.cast_sub, show ((y : ℝ)-x)*θ - (b y - (b x : ℝ)) =
        (θ*y - b y) - (θ*x - b x) by ring]
    exact herr _ hy _ hx
  let f := fun z : ℤ => (d : ℤ)*b z - a*z
  have hdiff (u v : ℤ) : (f u : ℝ) - f v =
      (d*θ-a)*((u : ℝ)-v) - d*((θ*u-b u)-(θ*v-b v)) := by
    unfold f
    push_cast
    ring
  have hbound : (S.card : ℝ)*t ≤ (t*M + 2)*(4*ε) := by
    apply count_labels ⟨x,hx⟩ f ht hd0 hspan hgap _ ht'
    · intro u hu v hv
      rw [hdiff]
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul, abs_of_pos hd0]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (herr u hu v hv) hd0.le)
    · intro u hu v hv huv
      have hh := hdiff u v
      rw [huv, sub_self] at hh
      rw [show t = |(d : ℝ)*θ-a| from rfl, ← abs_mul, sub_eq_zero.mp hh.symm,
        abs_mul, abs_of_pos hd0]
      exact mul_le_mul_of_nonneg_left (herr u hu v hv) hd0.le
    · linarith only [(le_div_iff₀ hα).mp hd', mul_le_mul_of_nonneg_left he hd0.le]
  refine ⟨d,hd,hd',a, (le_div_iff₀ (show 0 < α*M by linarith)).mpr ?_⟩
  change t*(α*M) ≤ 16*ε
  have hmt : 0 ≤ M*t := mul_nonneg (le_trans (abs_nonneg _) (hspan x hx x hx)) ht
  linarith only [hbound, mul_le_mul_of_nonneg_right hcard ht,
    mul_le_mul_of_nonneg_right he hmt, ht, ht']

#print axioms linear_return

end Scales.Upper.Weyl
