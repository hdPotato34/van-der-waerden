import DTransferSeed
import DTransferState

/-! The pruned growth argument with whole-description cores chosen after
pruning and before fixing any proposals or bridge menus. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Transport Transport.Walk
open scoped Classical BigOperators

variable {n N p k H m J : ℕ} [NeZero n] [NeZero N] [NeZero p]
  {T R : Type} [Fintype T] [Nonempty T] [Fintype R] {L γ Qstar : ℝ}
  {d : Data n p k H T R} {C₀ : Menu (Fin n) (ZMod p)}
  {o : Fin n → ZMod p} {v s : ℕ} {E : Finset (Index N n)}

theorem omitted_card {X : Type} [Fintype X] (A : Finset X) :
    (omitted A:ℝ) + A.card = Fintype.card X :=
  by exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ A)).trans card_univ

theorem loss_chain {X : Type} [Fintype X] {Y Z : Finset X} {a ε γ : ℝ}
    (hh : (omitted Y:ℝ) ≤ a) (hz : (Y.card:ℝ) ≤ Z.card + Y.card*ε)
    (he : ε ≤ γ) (hg : 0 ≤ γ) :
    (omitted Z:ℝ) ≤ a + γ*Fintype.card X := by
  have hv := (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg Y.card)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ Y)) hg)
  linarith [omitted_card Y,omitted_card Z]

private theorem sub_count {X : Type} {Y W : Finset X} {u : ℝ}
    (h : W ⊆ Y) (hh : ((Y \ W).card:ℝ) ≤ u) : (Y.card:ℝ) ≤ W.card + u := by
  have hsum : ((Y \ W).card:ℝ) + W.card = Y.card :=
    by exact_mod_cast card_sdiff_add_card_eq_card h
  linarith

theorem from_cores (h : Ready d C₀ o v E L s)
    (hf : Front C₀ k H (Fintype.card T) J m L Qstar γ d.η)
    (he : 100*(n:ℝ)*omitted E ≤ (Fintype.card (Index N n):ℝ)) :
    ∃ (f : T → Description n p R) (S A : T → Finset (Index N n))
      (q : ℕ → Proposal N n) (C : ℕ → Menu (Fin n) (ZMod p)) (Z : Finset (Index N n)),
      (∀ a, S a ⊆ E ∧ (∀ x ∈ S a, Task d C₀ o v a x L s (f a)) ∧ A a ⊆ S a ∧
        Core (near (S a)) (sigma n L) (toler (Fintype.card T) γ)
          (commonMin n (Fintype.card T) γ L) (A a)) ∧
      History d.A (fun l => (q l).1) (delta v q) C₀ C m J ∧ Z ⊆ E ∧
      (omitted Z:ℝ) ≤ 8*n*omitted E + γ*Fintype.card (Index N n) ∧
      ∀ y ∈ Z, AllGood d.D d.A d.b d.η (C J) (physical o v y) ∧
        ∀ a, ∃ x, x 0 ∈ A a ∧ x J = y ∧ Path shift E q J x ∧
          Success d.D d.A d.b d.η J J C (fun j => physical o v (x j)) := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hq : 1 ≤ (Fintype.card T:ℝ) := by exact_mod_cast Fintype.card_pos
  have ht := hf.rates
  have hJ := schedule hn hq ht.gamma_pos ht.gamma_le ht.P_nn ht.steps
  obtain ⟨Y,hy,hy',hsize,hc⟩ := prune refresh_stochastic refresh_expands hn E he
  change (omitted Y : ℝ) ≤ 8*n*omitted E at hsize
  have hden : 3*(Fintype.card (Index N n):ℝ) ≤ 4*Y.card := by
    linarith [omitted_card Y, pos_card (Index N n)]
  choose r hr hr' using h.desc
  choose f S A hs hclass hsub hcore using fun a => select (Q := Fintype.card T) (r a) hf.L_min hden hy (hr a)
    Fintype.card_pos ht.gamma_pos
  obtain ⟨q,W,hw,hmiss,hpath⟩ := growth hn refresh_stochastic hc hy' A
    (fun a => (hsub a).trans (hs a)) (fun a => core_relative (hcore a)) ht.gamma_pos hJ
  choose! x hx hfinal hpath' using hpath
  let point := fun (a : T) (y : Index N n) (j : ℕ) => physical o (v:ZMod p) (x a y j)
  obtain ⟨C,Z,hz,hC,hl',hsuc⟩ := batches (axis := fun l => (q l).1) (delta := delta v q)
    (x := point) (Z := W) (D := d.D) (A := d.A) d.bound ht.eta_nn ht.count
    (fun y h' a j hj => h.good _ (hy ((hpath' a y h').1 j hj)))
    (fun y h' a _ hj => path_physical o v (hpath' a y h') hj) J le_rfl
  refine ⟨f,S,A,q,C,Z,?_,hC,(hz.trans hw).trans hy,?_,?_⟩
  · intro a
    refine ⟨(hs a).trans hy,?_,hsub a,hcore a⟩
    intro z hz'
    rw [← hclass a z hz']
    exact hr' a z (hy (hs a hz'))
  · have hloss := bridge_loss ht.J_pos (pos_card T) ht.Q_pos ht.gamma_pos ht.eta_nn
      ht.trials ht.loss
    have hw' := sub_count hw hmiss
    have hg := ht.gamma_pos
    have hu := loss_chain hsize hw' le_rfl (by positivity)
    apply (loss_chain hu hl' hloss (by positivity)).trans
    linarith [mul_nonneg hg.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Index N n)))]
  · intro y hh
    constructor
    · obtain ⟨a⟩ := ‹Nonempty T›
      have hh' := (hsuc y hh a).1 J le_rfl
      simpa only [point,hfinal a y (hz hh)] using hh'
    · intro a
      have hp := hpath' a y (hz hh)
      exact ⟨x a y,hx a y (hz hh),hfinal a y (hz hh),
        ⟨fun t h' => hy (hp.1 t h'), hp.2⟩,hsuc y hh a⟩

#print axioms from_cores

end Scales.Double.Transfer
