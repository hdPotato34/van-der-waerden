import DEntCodes

/-! Combining axis-wise lists of codes. -/

noncomputable section
namespace Scales.Double.Records
open Finset Function Scales.Upper Real
open scoped Classical BigOperators

variable {p n H : ℕ} [Fact p.Prime] {U L δ : ℝ}
local notation "F" => ZMod p
local notation "X" => Fin (n+1) → ZMod p
local notation "Y" => Fin n → ZMod p


structure Deck (n p H : ℕ) where
  bad : Finset (Fin (n+1) → ZMod p)
  menu : Finset (Code n p H)

structure Deck.Good (D : Deck n p H) (i : Fin (n+1)) (U L δ B : ℝ) (f : (Fin (n+1) → F) → F → ℂ) : Prop where
  cost : (D.bad.card:ℝ) ≤ δ*(p:ℝ)^(n+1)
  card : (D.menu.card:ℝ) ≤ codeSize U L H
  sound : ∀ c ∈ D.menu, Sound U L i c
  cover : ∀ x ∉ D.bad, ∀ r, exp (-B) ≤ ‖f x r‖ →
    ∃ c ∈ D.menu, Accept U i c x ∧ c.1.val x = r

def Prepared (f : (Fin n → F) → F → ℂ) (B L : ℝ) :=
  ∃ E : Finset (Fin n → F), ∃ R : Shelf n p, (E.card:ℝ) ≤ exp (-B)*(p:ℝ)^n ∧
    (R.card:ℝ) ≤ exp L ∧ (∀ A ∈ R, A.Valid 1 L) ∧
    ∀ x ∉ E, ∀ r, exp (-B) ≤ ‖f x r‖ → ∃ A ∈ R, A.Hit x r

variable {B A : ℝ}

theorem deck_prepare (hu : 0 < U) (hl : L ≤ A) (hl₀ : 0 ≤ L) (hb : exp (-A) ≤ 1/U^Guard.A0)
    (hs : 1+(n+1:ℝ)*(H*L) ≤ A) (hc : (codeSize U L H)^(n+1) ≤ exp A)
    (hd : (n+1:ℝ)*δ ≤ exp (-B))
    {f : (Fin (n+1) → F) → F → ℂ} (D : Fin (n+1) → Deck n p H) (hD : ∀ i, (D i).Good i U L δ B f) :
    Prepared f B A := by
  let M := Fintype.piFinset (fun i => (D i).menu)
  refine ⟨univ.biUnion (fun i => (D i).bad),M.image (assemble U),?_,?_,?_,?_⟩
  · apply (union_card univ _ (fun i _ => (hD i).cost)).trans
    rw [card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  · apply le_trans _ hc
    apply (Nat.cast_le.mpr card_image_le).trans
    rw [show M.card = ∏ i, (D i).menu.card from Fintype.card_piFinset _,Nat.cast_prod]
    have he : (codeSize U L H)^(n+1) =
        ∏ _i : Fin (n+1), codeSize U L H := by simp
    rw [he]
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hD i).card)
  · intro R hR
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hR
    exact assemble_valid hu hl hl₀ hb hs (fun i => (hD i).sound _ (Fintype.mem_piFinset.mp hc i))
  · intro x hx r hr
    choose c hm ha he using fun i => (hD i).cover x
      (fun h => hx (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)) r hr
    exact ⟨assemble U c, mem_image_of_mem _ (Fintype.mem_piFinset.mpr hm),
      fun i => ⟨ha i,(he i).trans (he 0).symm⟩,he 0⟩

end Scales.Double.Records
