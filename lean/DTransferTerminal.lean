import DTransferPayoff
import DTransferConstants

/-! Terminal arity. Flatten all constant vectors simultaneously. The same
ordinary subbox preserves the penalized payoff of all previous stages. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Transport Transport.Walk
open scoped Classical BigOperators

variable {n N U p k H m J B₀ : ℕ} [NeZero n] [NeZero N] [NeZero U] [NeZero p]
  {T R : Type} [Fintype T] [Nonempty T] [Fintype R] {L B γ Qstar pen : ℝ}
  {d : Data n p k H T R} {C₀ : Menu (Fin n) (ZMod p)}
  {o : Fin n → ZMod p} {v s : ℕ} {E : Finset (Index N n)}
  {g : (Fin n → ZMod p) → ℝ}

omit [NeZero n] [NeZero p] in
theorem discard (g : (Fin n → ZMod p) → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (ha : 2 ≤ pen) (hγ : 0 ≤ γ) (hU : U ≤ N) (ht : n*(U:ℝ) ≤ γ*N)
    (he : ¬100*(n:ℝ)*omitted E ≤ (Fintype.card (Index N n):ℝ))
    (o : Fin n → ZMod p) (v : ℕ) :
    ∃ o' : Fin n → ZMod p, payoff g o v E (100*n*pen) ≤
      payoff g o' (v*1) (∅ : Finset (Index U n)) pen + 20*pen*γ := by
  have h0 : (omitted (∅ : Finset (Index N n)):ℝ) ≤
      100*n*omitted E + 2*γ*Fintype.card (Index N n) := by
    have hh := omitted_card (∅ : Finset (Index N n))
    simp only [card_empty,Nat.cast_zero,add_zero] at hh
    rw [hh]
    exact (not_le.mp he).le.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨l,Y,_,hy,hh⟩ := subbox ha hg (e := 1) (by simpa using hU) le_rfl
    (by simpa using ht) hγ h0 o v
  have hem : Y = ∅ := eq_empty_of_forall_notMem fun z hz => notMem_empty _ (hy z hz)
  rw [hem] at hh
  exact ⟨_,hh.trans (by linarith [mul_nonneg (by linarith : 0 ≤ pen) hγ])⟩

theorem terminal_round (h : Ready d C₀ o v E L 0)
    (hf : Front C₀ k H (Fintype.card T) J m L Qstar γ d.η)
    (hB : d.b^2 = (B₀:ℝ)) (hbudget : B = budget (Fintype.card R) J B₀ L)
    (hU : Constants n (Fintype.card T) (Fintype.card R) N U B γ)
    (hg : ∀ x, |g x| ≤ 1) (ha : 2 ≤ pen) :
    ∃ (C' : Menu (Fin n) (ZMod p)) (o' : Fin n → ZMod p) (e : ℕ) (Z : Finset (Index U n)),
      C₀ ≤ C' ∧ Within d.A C₀ C' m J ∧ 0 < e ∧ e*U ≤ N ∧
      Resolved d C' o' (v*e) Z B ∧
      (∀ z ∈ Z, ∃ x ∈ E, physical o' (↑(v*e) : ZMod p) z = physical o v x) ∧
      payoff g o v E (100*n*pen) ≤ payoff g o' (v*e) Z pen + 20*pen*γ := by
  let t := 8*Fintype.card T*Fintype.card R
  have hγ := hf.rates.gamma_pos
  have hL : 0 ≤ L := by linarith [hf.L_min]
  have hsize (e : ℕ) (he : e ≤ U^t) : e*U ≤ N ∧ n*(e:ℝ)*U ≤ γ*N := by
    have he' : e*U ≤ U^(t+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ he
    refine ⟨he'.trans hU.step,?_⟩
    rw [mul_assoc, ← Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he') (Nat.cast_nonneg _)).trans
      (by rw [Nat.cast_pow]; exact hU.tail)
  by_cases hd : 100*(n:ℝ)*omitted E ≤ (Fintype.card (Index N n):ℝ)
  · obtain ⟨C,Z,f,hc,hw,hz,hl,hs⟩ := stage h hf hB hbudget hd
    choose c hconst using fun a => constant_values (hs.valid a)
    obtain ⟨e,he,he',hquiet⟩ := simultaneous v c U
    have hsz := hsize e he'
    have hZ : (omitted Z:ℝ) ≤ 100*n*omitted E + 2*γ*Fintype.card (Index N n) := by
      linarith [show 0 ≤ (n:ℝ)*omitted E by positivity,
        show 0 ≤ γ*Fintype.card (Index N n) by positivity]
    obtain ⟨l,Y,hpl,hy,hpay⟩ := subbox ha hg hsz.1 he hsz.2 hγ.le hZ o v
    refine ⟨C,origin o v l,e,Y,hc,hw,he,hsz.1,⟨hs.avail,?_,?_⟩,?_,?_⟩
    · intro z hzy
      rw [hpl.physical he]
      exact hs.good _ (hy z hzy)
    · intro a z hzy
      rw [hpl.physical he]
      have hzz := hy z hzy
      have hid := hs.eqn a _ hzz
      rw [hconst a _ (hs.dom a _ (hs.sub a (hs.source a _ hzz)))] at hid
      apply eliminate (by positivity) hL hid (hs.rows a _ hzz) (hquiet a)
      have he'' : (e:ℝ) ≤ (U:ℝ)^t := by exact_mod_cast he'
      apply le_trans _ hU.error
      rw [mul_add]
      apply add_le_add le_rfl
      apply le_trans (mul_le_mul_of_nonneg_right he'' (by positivity))
      exact le_of_eq (by unfold t; ring)
    · intro z hzy
      exact ⟨_,hz (hy z hzy),hpl.physical he z o v⟩
    · exact hpay.trans (by linarith [mul_nonneg (by linarith : 0 ≤ pen) hγ.le])
  · have hsz := hsize 1 (one_le_pow₀ (NeZero.pos U))
    obtain ⟨o',hh⟩ := discard g hg ha hγ.le (U := U) (by simpa using hsz.1)
      (by simpa using hsz.2) hd o v
    refine ⟨C₀,o',1,∅,le_rfl,?_,zero_lt_one,hsz.1,⟨h.avail,by simp,by simp⟩,by simp,hh⟩
    intro i
    exact (card_union_le _ _).trans ((Nat.add_le_add_left (Delete.card_core _) _).trans
      (Nat.le_add_right _ _))

#print axioms terminal_round
end Scales.Double.Transfer
