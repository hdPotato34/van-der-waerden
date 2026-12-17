import DTransportProposals
import DTransportLoss
import DTransportBox

/-! Shared paths and shared menus for all tasks in propagation.tex. -/

noncomputable section
namespace Scales.Double.Transport
open Finset Delete Walk Real
open scoped Classical

/-- Rounding J upward from the stated schedule suffices. -/
theorem schedule {n Q P γ : ℝ} {J : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ Q)
    (hg : 0 < γ) (hgu : γ ≤ 1) (hp : 0 ≤ P)
    (hJ : 100*n*(1+P+log (100*Q/γ)) ≤ J) :
    16*n*(P+log (100*Q/γ)) ≤ J := by
  have hl : 0 ≤ log (100*Q/γ) := log_nonneg (by rw [le_div_iff₀ hg]; linarith)
  apply le_trans _ hJ
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)

private theorem combine_losses {X : Type} [Fintype X] {Y Z : Finset X}
    {a ε γ : ℝ} (hg : 0 ≤ γ)
    (hy : (omitted Y:ℝ) ≤ a + γ/100*Fintype.card X)
    (hz : (Y.card:ℝ) ≤ Z.card + Y.card*ε) (he : ε ≤ γ/10) :
    (omitted Z:ℝ) ≤ a+γ*Fintype.card X := by
  have count (A : Finset X) : (omitted A:ℝ) + A.card = Fintype.card X :=
    by exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ A)).trans card_univ
  have h := (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg Y.card)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ Y)) (by positivity))
  linarith [count Y,count Z,mul_nonneg hg (Nat.cast_nonneg (α:=ℝ) (Fintype.card X))]

variable {T : Type} [Fintype T] [Nonempty T]
  {p n N : ℕ} [NeZero p] [NeZero n] [NeZero N] {k H m J : ℕ}
  {D : Box (ZMod p) n → Finset (ZMod p)} {A : Offsets (Fin n) (ZMod p) k H}
  {C₀ : Menu (Fin n) (ZMod p)} {o : Box (ZMod p) n} {v : ZMod p}
  {E : Finset (Index N n)} {P b η Q γ : ℝ}

/-- The endpoint set, proposals and menu history are shared even when
the choices of starting record and of actual paths are task dependent. -/
theorem paths {R : T → Type} (r : ∀ a, Index N n → R a)
    (he : 100*(n:ℝ)*(omitted E) ≤ (Fintype.card (Index N n):ℝ))
    (hr : ∀ a, ((E.image (r a)).card:ℝ) ≤ exp P)
    (hg : 0 < γ) (hj : 1 ≤ J)
    (hJ : 16*(n:ℝ)*(P+log (100*Fintype.card T/γ)) ≤ J)
    (hb : 1 ≤ b) (hη : 0 ≤ η) (hp : 0 < Q)
    (hq : ((∏ i, (1 + (C₀ i).card + ell k H ^ 3 + 8*J*m*ell k H) : ℕ):ℝ) ≤ Q)
    (hm : 10*log (100*Fintype.card T*J*Q/γ) ≤ m)
    (hcost : 1000*Fintype.card T*J^2*Q*m*η ≤ γ)
    (hgood : ∀ x ∈ E, AllGood D A b η C₀ (physical o v x)) :
    ∃ (f : ∀ a, R a) (q : ℕ → Proposal N n) (C : ℕ → Menu (Fin n) (ZMod p))
      (Z : Finset (Index N n)),
      History A (fun l => (q l).1) (delta v q) C₀ C m J ∧ Z ⊆ E ∧
      (omitted Z:ℝ) ≤ 8*n*(omitted E) + γ*Fintype.card (Index N n) ∧
      ∀ y ∈ Z, AllGood D A b η (C J) (physical o v y) ∧
        ∀ a, ∃ x, r a (x 0) = f a ∧ x J = y ∧ Path shift E q J x ∧
          Success D A b η J J C (fun j => physical o v (x j)) := by
  obtain ⟨f,q,Y,W,hy,_,hw,hl,hpaths⟩ := proposals r E he hr hg hJ
  choose! x hx hfinal hpath using hpaths
  let point := fun (a : T) (y : Index N n) (j : ℕ) => physical o v (x a y j)
  obtain ⟨C,Z,hz,hc,hl',hs⟩ := batches (axis := fun l => (q l).1) (delta := delta v q)
    (x := point) (Z := W) (D := D) (A := A) hb hη hq
    (fun y h a j hj => hgood _ (hy ((hpath a y h).1 j hj)))
    (fun y h a _ hj => path_physical o v (hpath a y h) hj) J le_rfl
  have hloss := bridge_loss hj (pos_card T) hp hg hη hm hcost
  refine ⟨f,q,C,Z,hc,(hz.trans hw).trans hy,combine_losses hg.le hl hl' hloss,?_⟩
  intro y h
  constructor
  · obtain ⟨a⟩ := ‹Nonempty T›
    have hh := (hs y h a).1 J le_rfl
    simpa only [point,hfinal a y (hz h)] using hh
  · intro a
    have hp' := hpath a y (hz h)
    exact ⟨x a y,hx a y (hz h),hfinal a y (hz h),
      ⟨fun t ht => hy (hp'.1 t ht),hp'.2⟩,hs y h a⟩

#print axioms paths

end Scales.Double.Transport
