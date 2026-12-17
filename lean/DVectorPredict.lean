import DVectorGain

/-! Exponential weights on a common alphabet with one update per cell.
The chosen prediction depends only on the labels revealed before that cell. -/
noncomputable section
namespace Scales.Double.VectorGrid
open Real Finset
open scoped BigOperators Classical

variable {A I J U X C : Type} [Fintype A] [Nonempty A] [Fintype I] [Nonempty I]
  [Fintype J] [Nonempty J] [Fintype U] [Nonempty U] [Fintype X] [Nonempty X]

theorem predict (f : I → J → A → ℝ) (hf : ∀ i j a, 0 ≤ f i j a ∧ f i j a ≤ 1)
    (L : X → U → A) (z : I → X → J → ℝ)
    (hz : ∀ i x j, (𝔼 u, f i j (L x u)) = z i x j)
    (label : I → X → C) (decode : C → J → ℝ) {η : ℝ}
    (he : 0 < η) (he' : η ≤ 1/4)
    (hy : ∀ i x j, |z i x j - decode (label i x) j| ≤ 2*η/15)
    (hlen : log (Fintype.card A) ≤ Fintype.card I * η^2 / 8) :
    ∃ (i : I) (D : X → J → ℝ), (∀ x j, 0 ≤ D x j ∧ D x j ≤ 1) ∧
      (∀ x y, (∀ l, l ≠ i → label l x = label l y) → D x = D y) ∧
      (𝔼 x, ‖z i x - D x‖) ≤ η := by
  by_contra hno
  have grow (S : Finset I) : ∃ w : X → A → ℝ,
      (∀ x y, (∀ i ∈ S, label i x = label i y) → w x = w y) ∧
      (∀ x, ∑ a, exp (w x a) ≤ Fintype.card A) ∧
      S.card * (2*η^2/15) ≤ 𝔼 x, 𝔼 u, w x (L x u) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ _ => 0,fun _ _ _ => rfl,by simp,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨w,hw,hcap,hgain⟩ := ih
      let D := fun x => pred (w x) (f i)
      have hd : ∀ x j, 0 ≤ D x j ∧ D x j ≤ 1 :=
        fun x j => Grid.range_prediction _ _ (hf i j)
      have hD : ∀ x y, (∀ l, l ≠ i → label l x = label l y) → D x = D y := by
        intro x y h
        unfold D
        rw [hw x y (fun l hl => h l (by rintro rfl; exact hi hl))]
      have herr : η ≤ 𝔼 x, ‖z i x - D x‖ :=
        le_of_not_ge (fun h => hno ⟨i,D,hd,hD,h⟩)
      refine ⟨fun x => update (w x) (f i) η (decode (label i x)),?_,?_,?_⟩
      · intro x y h
        dsimp only
        rw [hw x y (fun l hl => h l (mem_insert_of_mem hl)),h i (mem_insert_self _ _)]
      · exact fun x => (cap _ _ _ he he' (hf i)).trans (hcap x)
      · have hg := expect_le_expect (s := (univ : Finset X)) fun x _ =>
          update_gain (w x) (f i) (L x) _ _ he (hy i x) (hz i x)
        rw [expect_add_distrib,← mul_expect,expect_sub_distrib,expect_sub_distrib,
          Fintype.expect_const,Fintype.expect_const] at hg
        rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
        apply le_trans _ hg
        unfold D at herr
        linarith only [hgain,mul_le_mul_of_nonneg_left herr he.le]
  obtain ⟨w,_,hcap,hgain⟩ := grow univ
  rw [card_univ] at hgain
  have hc : (𝔼 x, 𝔼 u, w x (L x u)) ≤ log (Fintype.card A) := by
    refine expect_le univ_nonempty fun x _ => expect_le univ_nonempty fun u _ => ?_
    have hb := (single_le_sum (f := fun a => exp (w x a))
      (fun a _ => (exp_pos _).le) (mem_univ (L x u))).trans (hcap x)
    exact (log_exp (w x (L x u))).symm.le.trans (log_le_log (exp_pos _) hb)
  linarith only [hgain,hc,hlen,show 0 < Fintype.card I * η^2 by positivity]

#print axioms predict
end Scales.Double.VectorGrid
