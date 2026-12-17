import Colour
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Apply finite support avoidance when each label occurs at most d times. -/
namespace Scales.Convolution
open Finset Real
open scoped Classical

variable {k d r C : ℕ}

theorem support_bound {A : Type} (w : Fin k → A) (hd : 0 < d)
    (hm : ∀ J : Finset (Fin k), (∀ i ∈ J, ∀ j ∈ J, w i = w j) → J.card ≤ d) :
    ⌈(k:ℝ)/d⌉₊ ≤ (univ.image w).card := by
  have hf (x : A) : (univ.filter fun i => w i = x).card ≤ d :=
    hm _ fun _ hi _ hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have h : k ≤ (univ.image w).card * d := calc
    k = (univ : Finset (Fin k)).card := by simp
    _ = ∑ x ∈ univ.image w, (univ.filter fun i => w i = x).card := card_eq_sum_card_image _ _
    _ ≤ ∑ _ ∈ univ.image w, d := sum_le_sum fun x _ => hf x
    _ = _ := by simp
  rw [Nat.ceil_le,div_le_iff₀ (by positivity)]
  exact_mod_cast h

theorem colour_words {A X : Type} [Nonempty X] (W : X → Fin k → A)
    (h : Pinning.Coded W C) (hd : 0 < d) (hr : 2 ≤ r)
    (hcost : C*r < r^⌈(k:ℝ)/d⌉₊) :
    ∃ f : A → Fin r, ∀ x : X,
      (∀ J : Finset (Fin k), (∀ i ∈ J, ∀ j ∈ J, W x i = W x j) → J.card ≤ d) →
      ∀ b : Fin r, ∃ i : Fin k, f (W x i) ≠ b := by
  let _ : NeZero r := ⟨by omega⟩
  obtain ⟨c,hc⟩ := h
  let L := fun x => univ.image (W x)
  let S := (univ.image fun i : Fin C => L (Function.invFun c i)).filter
    fun s => ⌈(k:ℝ)/d⌉₊ ≤ s.card
  have hS : S.card ≤ C :=
    (card_filter_le _ _).trans (card_image_le.trans (by simp))
  obtain ⟨f,hf⟩ := Scales.Colour.avoid S (m := ⌈(k:ℝ)/d⌉₊)
    (fun _ hs => (mem_filter.mp hs).2) ((Nat.mul_le_mul_right r hS).trans_lt hcost)
  refine ⟨f, ?_⟩
  intro x hm b
  have hx : L x ∈ S := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨c x, mem_univ _, ?_⟩, support_bound (W x) hd hm⟩
    have he : W (Function.invFun c (c x)) = W x :=
      hc _ _ (Function.invFun_eq ⟨x,rfl⟩)
    unfold L
    rw [he]
  obtain ⟨a,ha,hne⟩ := hf _ hx b
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact ⟨i,hne⟩

end Scales.Convolution
