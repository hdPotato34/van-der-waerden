import DInitialBox

/-! Application to the actual table spectrum. -/
noncomputable section
namespace Scales.Double.Initial
open Scales.Upper Transfer Transport Delete Finset Real Entropy
open scoped Classical BigOperators

variable {n p k H r G : ℕ} {M B α L Ltop D γ η X : ℝ} {A : Type} [Fintype A]
  [Fact p.Prime]
local notation "F" => ZMod p
local notation "Pt" => Fin n → F

theorem spectral_pos (P : Table p (n+1) A) (hn : 1 ≤ n)
    (hc : log (Fintype.card (Vertex n → A)) ≤ M)
    (hr : rankBound M α ≤ r)
    (hb : Bounds n p r k H G α B L Ltop D γ η X)
    (hst : Stages n p r k H G L Ltop D γ η)
    (hp : Almost (spectrum (C := fun _ => A) P.moving P.right M α) B α) :
    Order.BoxPayoff (spectrum (C := fun _ => A) P.moving P.right M α) α X := by
  apply box hn hb hst hp
  · intro i t u v s hs hd
    exact (grid_bound (C := fun _ => A) P.moving P.right hc k i t u v s hs hd).trans
      (Nat.mul_le_mul_right _ hr)
  · intro x s hs hd
    exact (single_bound (C := fun _ => A) P.moving P.right hc x s hs hd).trans hr

theorem of_witness (P : Table p (n+1) A) {E : Finset (Pt)}
    {Q : Finset (Records.Record (Fin n) p)}
    (he : (E.card:ℝ) ≤ α/8 * (p:ℝ)^n) (hq : (Q.card:ℝ) ≤ exp B)
    (hv : ∀ r ∈ Q, r.Valid 1 B)
    (hh : ∀ y ∉ E, ∀ i ξ, exp (-(4*level M α)) ≤
      ‖witness (C := fun _ => A) P.moving i y ξ‖ → ∃ r ∈ Q, r.Hit y ξ) :
    Almost (spectrum (C := fun _ => A) P.moving P.right M α) B α := by
  refine ⟨E,?_,Q,hq,hv,?_⟩
  · simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow] using! he
  · intro x ξ hx
    by_cases h : x ∈ E
    · simp [Delete.drop,h] at hx
    rw [Delete.drop,ite_eq_right h] at hx
    obtain ⟨i,hi⟩ := (spectrum_witness (C := fun _ => A) P.moving P.right M α x ξ hx).2
    exact hh _ h i ξ (by simpa only [threshold,neg_mul] using hi)

#print axioms spectral_pos
#print axioms of_witness
end Scales.Double.Initial
