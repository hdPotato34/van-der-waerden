import DTransferReference
import DEntPatch

/-! Reference patches and the exceptional sources that they miss. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Records Transport Transport.Walk
open scoped Classical BigOperators

variable {X T R : Type} [Fintype T] [Nonempty T]

omit [Nonempty T] in
theorem trim_all [Fintype X] [Nonempty X] (Y : Finset X) (P : T → X → Prop)
    {ε : ℝ} (h : ∀ a, (𝔼 x, bit (x ∈ Y ∧ ¬ P a x)) ≤ ε) :
    ∃ Z ⊆ Y, (Y.card:ℝ) ≤ Z.card + (Fintype.card T * ε)*Fintype.card X ∧
      ∀ x ∈ Z, ∀ a, P a x := by
  let Z := Y.filter fun x => ∀ a, P a x
  refine ⟨Z,filter_subset _ _,?_,fun x hx => (mem_filter.mp hx).2⟩
  have he : (𝔼 x, bit (x ∈ Y ∧ ¬ ∀ a, P a x)) ≤ Fintype.card T * ε := by
    calc
      _ ≤ 𝔼 x, ∑ a, bit (x ∈ Y ∧ ¬ P a x) := by
        apply expect_le_expect
        intro x _
        by_cases hx : x ∈ Y ∧ ¬ ∀ a, P a x
        · obtain ⟨a,ha⟩ := not_forall.mp hx.2
          apply le_trans _ (single_le_sum (f := fun b => bit (x ∈ Y ∧ ¬P b x))
            (fun _ _ => bit_nn _) (mem_univ a))
          exact bit_mono (fun _ => ⟨hx.1,ha⟩)
        · rw [show bit (x ∈ Y ∧ ¬∀ a, P a x) = 0 by unfold bit; exact ite_eq_right hx]
          exact sum_nonneg fun _ _ => bit_nn _
      _ ≤ _ := by
        rw [expect_sum_comm]
        simpa using sum_le_sum (s := univ) fun a _ => h a
  have hs := split_filter Y (fun x => ∀ a, P a x)
  have hd : density Y ≤ density Z + Fintype.card T * ε := hs.trans_le (by
    exact add_le_add le_rfl he)
  unfold density at hd
  have hpos := pos_card X
  field_simp at hd
  linarith

variable {n N p k H U W : ℕ} [NeZero N] [NeZero U] [Fact p.Prime]
  [Fintype R] {L B γ : ℝ} {d : Data n p k H T R}
  {C : Menu (Fin n) (ZMod p)} {o : Fin n → ZMod p} {v s : ℕ}
  {Z : Finset (Index N n)} {f : Frame n N p T R}

def patchDensity (n : ℕ) (L : ℝ) := retained n (sigma n L/8) (n+1)

structure References (n N Q W : ℕ) (L : ℝ) : Prop where
  min : n+8 ≤ W
  dim : 2^n ≤ W
  base : 2*exp L ≤ (W:ℝ)
  mass : 4 ≤ patchDensity n L * W
  width : W^widthCost Q ⌈L⌉₊ n ≤ N

theorem prepare (h : Staged d C o v Z L B γ s f) (hN : N ≤ p)
    (hL : 0 ≤ L) (hγ : 0 < γ) (hU : U ≤ W)
    (hw : References n N (Fintype.card T) W L) :
    ∃ e : ℕ, 1 ≤ e ∧ e*W ≤ N ∧ ∃ (P : T → Patch n p N U) (Y : Finset (Index N n)),
      (∀ a, (P a).Valid (f.f a) (f.A a) e v W (patchDensity n L)) ∧ Y ⊆ Z ∧
      (Z.card:ℝ) ≤ Y.card + γ*Fintype.card (Index N n) ∧
      ∀ y ∈ Y, ∀ a, Usable (f.S a) (commonMin n (Fintype.card T) γ L)
        (P a) (f.src a y) := by
  let δ := toler (Fintype.card T) γ
  let τ := commonMin n (Fintype.card T) γ L
  let D := fun a => refs (f.S a) (f.A a) Z (f.src a) δ τ
  have hs : 0 < sigma n L/8 := div_pos (sigma_pos _ _) (by norm_num)
  have hs' : sigma n L/8 ≤ 1 := by
    have he : sigma n L ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
    linarith
  have hd : 0 < δ := toler_pos Fintype.card_pos hγ
  have hsub (a : T) : D a ⊆ f.A a := filter_subset _ _
  obtain ⟨e,he,he',P,hp⟩ := patches (U := U) (δ := sigma n L/8) (v := v) f.f D h.valid
    (fun a x hx => h.dom a x (h.sub a (hsub a hx)))
    (fun a => refs_dense hd (h.core a) (h.source a)) hN hU hw.min hw.dim hw.base hs hs'
    hw.mass hw.width
  have hb := (retained_bounds n (n+1) hs hs').1
  obtain ⟨Y,hy,hl,hu⟩ := trim_all Z (fun a x => Usable (f.S a) τ (P a) (f.src a x))
    (fun a => bad_sources (hp a) hb)
  refine ⟨e,he,he',P,Y,?_,hy,?_,hu⟩
  · intro a
    exact ⟨(hp a).mass,(hp a).law,fun z ω hh => hsub a ((hp a).mem z ω hh),
      (hp a).small,(hp a).affine⟩
  · apply hl.trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    change (Fintype.card T:ℝ)*(4*δ) ≤ γ
    unfold δ toler
    have ht := pos_card T
    field_simp
    linarith

#print axioms prepare
end Scales.Double.Transfer
