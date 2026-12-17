import Pinning.Arrangement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-! Finite r-colourings from a bound on progression words.
Only the labels in the finitely many tested supports are sampled. -/
namespace Scales

open Finset
open scoped Classical
noncomputable section

namespace Colour
variable {α : Type} {k r m : ℕ}

theorem support_size (w : Fin k → α)
    (h : ∀ i j l, i < j → j < l → w i = w j → w i = w l → False) :
    k ≤ 2 * (univ.image w).card := by
  have hf (x : α) : (univ.filter fun i => w i = x).card ≤ 2 := by
    let s := univ.filter fun i => w i = x
    by_contra! hn
    have hs : 3 ≤ s.card := hn
    let f : Fin 3 ↪o Fin k := s.orderEmbOfCardLe hs
    have he (i : Fin 3) : w (f i) = x := (mem_filter.mp (s.orderEmbOfCardLe_mem hs i)).2
    exact h _ _ _ (f.strictMono (show (0 : Fin 3) < 1 by decide))
      (f.strictMono (show (1 : Fin 3) < 2 by decide))
      ((he 0).trans (he 1).symm) ((he 0).trans (he 2).symm)
  calc
    k = (univ : Finset (Fin k)).card := by simp
    _ = ∑ x ∈ univ.image w, (univ.filter fun i => w i = x).card := card_eq_sum_card_image _ _
    _ ≤ ∑ _ ∈ univ.image w, 2 := sum_le_sum fun x _ => hf x
    _ = _ := by simp [mul_comm]

variable [NeZero r]

private def read (L : Finset α) (f : ↥L → Fin r) (i : α) :=
  if hi : i ∈ L then f ⟨i,hi⟩ else 0

private def bad (L S : Finset α) (b : Fin r) :=
  univ.filter fun f : ↥L → Fin r => ∀ i ∈ S, read L f i = b

/-- Overwrite a forced monochromatic support by any pattern.
The former colours on the support are known, so the map is injective. -/
private theorem overwrite (L S : Finset α) (hS : S ⊆ L) (b : Fin r) :
    (bad L S b).card * r^S.card ≤ Fintype.card (↥L → Fin r) := by
  let write : ↥(bad L S b) × (↥S → Fin r) → (↥L → Fin r) :=
    fun ⟨f,g⟩ i => if hi : i.val ∈ S then g ⟨i.val,hi⟩ else f.val i
  have hi : Function.Injective write := by
    rintro ⟨f,g⟩ ⟨f',g'⟩ h
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext i
      by_cases hm : i.val ∈ S
      · have he := (mem_filter.mp f.property).2 i.val hm
        have he' := (mem_filter.mp f'.property).2 i.val hm
        simpa only [read, dite_eq_left i.property] using he.trans he'.symm
      · simpa [write,hm] using congrFun h i
    · funext i
      simpa [write,i.property] using congrFun h ⟨i.val,hS i.property⟩
  have h := Fintype.card_le_of_injective write hi
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe] at h
  exact h

theorem avoid (A : Finset (Finset α)) (hm : ∀ S ∈ A, m ≤ S.card)
    (hh : A.card * r < r^m) :
    ∃ f : α → Fin r, ∀ S ∈ A, ∀ b : Fin r, ∃ i ∈ S, f i ≠ b := by
  let L := A.biUnion id
  let J := A ×ˢ (univ : Finset (Fin r))
  let E := fun j : Finset α × Fin r => bad L j.1 j.2
  let M := Fintype.card (↥L → Fin r)
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hM : 0 < M := Fintype.card_pos
  have hJ : J.card < r^m := by simpa [J] using hh
  have hE (j) (hj : j ∈ J) : (E j).card * r^m ≤ M := by
    have hs := (mem_product.mp hj).1
    have ht : j.1 ⊆ L := fun i hi => mem_biUnion.mpr ⟨j.1,hs,hi⟩
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (hm _ hs))).trans
      (overwrite L j.1 ht j.2)
  have hlt : (J.biUnion E).card < (univ : Finset (↥L → Fin r)).card := by
    rw [card_univ]
    apply Nat.lt_of_mul_lt_mul_right (a := r^m)
    calc
      _ ≤ (∑ j ∈ J, (E j).card) * r^m := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ j ∈ J, (E j).card * r^m := sum_mul _ _ _
      _ ≤ ∑ _ ∈ J, M := sum_le_sum hE
      _ = J.card * M := by simp
      _ < r^m * M := Nat.mul_lt_mul_of_pos_right hJ hM
      _ = _ := Nat.mul_comm _ _
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨read L f, ?_⟩
  intro S hs b
  by_contra! h
  apply hf
  exact mem_biUnion.mpr ⟨(S,b), mem_product.mpr ⟨hs,mem_univ _⟩,
    mem_filter.mpr ⟨mem_univ _,h⟩⟩

end Colour

/-- Arbitrarily many colours are allowed. We filter the list of coded
words by support size so that stationary progressions can be counted too. -/
theorem colour {k N r H : ℕ} {α : Type} (F : ℕ → α)
    (h : Pinning.Coded (fun a : ℕ × ℕ => fun i : Fin k => F (a.1 + i.val*a.2)) H)
    (hd : ∀ a d : ℕ, 0 < d → a+(k-1)*d < N → ∀ i j l : Fin k, i < j → j < l →
      F (a+i.val*d) = F (a+j.val*d) → F (a+i.val*d) = F (a+l.val*d) → False)
    (hr : 2 ≤ r) (hh : H*r < r^(k/2)) :
    ∃ χ : Fin N → Fin r, ∀ a d : ℕ, 0 < d → a+(k-1)*d < N → ∀ b : Fin r,
      ∃ j < k, ∃ hj : a+j*d < N, χ ⟨a+j*d,hj⟩ ≠ b := by
  let _ : NeZero r := ⟨by omega⟩
  obtain ⟨c,hc⟩ := h
  let W := fun a : ℕ × ℕ => fun i : Fin k => F (a.1 + i.val*a.2)
  let L := fun a => univ.image (W a)
  let A := (univ.image fun i : Fin H => L (Function.invFun c i)).filter
    fun S => k/2 ≤ S.card
  have hA : A.card ≤ H :=
    (card_filter_le _ _).trans (card_image_le.trans (by simp))
  obtain ⟨f,hf⟩ := Colour.avoid A (m := k/2) (fun _ hs => (mem_filter.mp hs).2)
    ((Nat.mul_le_mul_right r hA).trans_lt hh)
  refine ⟨fun i => f (F i.val), ?_⟩
  intro a d hpos hfit b
  have hcard : k ≤ 2 * (L (a,d)).card := Colour.support_size (W (a,d)) (hd a d hpos hfit)
  have hmem : L (a,d) ∈ A := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨c (a,d), mem_univ _, ?_⟩, by omega⟩
    have he : W (Function.invFun c (c (a,d))) = W (a,d) :=
      hc _ _ (Function.invFun_eq ⟨(a,d),rfl⟩)
    unfold L
    rw [he]
  obtain ⟨x,hx,hne⟩ := hf _ hmem b
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  have hj := (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : j.val ≤ k-1)) a).trans_lt hfit
  exact ⟨j.val,j.isLt,hj,hne⟩

end
end Scales

#print axioms Scales.colour
