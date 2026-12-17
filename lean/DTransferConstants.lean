import DTransferStage
import VectorReturn

/-! One common return multiplier for the terminal vector of constants. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Transport Transport.Walk Scales.Upper
open scoped Classical BigOperators

variable {p n N U e : ℕ} [NeZero p] [NeZero U] {R T : Type} [Fintype R] [Fintype T]
    {v : ℕ} {L B : ℝ}

omit [Fintype R] in
theorem constant_values {f : Description n p R} (h : f.Valid v L 0) :
    ∃ c : R → ZMod p, ∀ y, f.dom y → f.eval y = c := by
  by_cases hn : ∃ x, f.dom x
  · obtain ⟨x,hx⟩ := hn
    refine ⟨f.eval x,?_⟩
    intro y hy
    have he (a : ↥f.active) : a.val.val y = a.val.val x := by
      apply h.cert.dep _ (h.sub a.property) _ hy _ hx
      intro i hi
      have hem := card_eq_zero.mp (Nat.eq_zero_of_le_zero (h.arity _ a.property))
      simp [hem] at hi
    simp only [Description.eval,he]
  · exact ⟨0,fun y hy => (hn ⟨y,hy⟩).elim⟩

theorem simultaneous (v : ℕ) (c : T → R → ZMod p) (U : ℕ) [NeZero U] :
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ U^(8*Fintype.card T*Fintype.card R) ∧
      ∀ a i, Quiet ((↑(v*e):ZMod p)*c a i) (1/(U:ℝ)^8) := by
  let E := Fintype.equivFin (T × R)
  let g := fun j => (v:ZMod p)*c (E.symm j).1 (E.symm j).2
  obtain ⟨e,he,he',h⟩ := Return.linear (by exact NeZero.pos (U^8))
    (fun j => (g j).val/(p:ℝ))
  refine ⟨e,he,?_,?_⟩
  · rw [Fintype.card_prod,← pow_mul,← mul_assoc] at he'
    exact he'
  · intro a i
    have hq := Quiet.of_near_mul (x := g (E (a,i))) (h (E (a,i)))
    simp only [g,Equiv.symm_apply_apply,Nat.cast_pow] at hq
    rw [Nat.cast_mul,mul_comm (v:ZMod p),mul_assoc]
    exact hq

omit [NeZero p] [NeZero U] in
theorem eliminate {Y : Type} [Fintype Y] {K c : R → ZMod p} {u : Y → ZMod p}
    {M : R → R → ℤ} {ε δ : ℝ} (hd : 0 ≤ δ) (hL : 0 ≤ L)
    (h : IdentityAt (v:ZMod p) (exp B) ε K (mv M c) u)
    (hm : Rows M (exp B / exp L))
    (hc : ∀ i, Quiet ((↑(v*e):ZMod p)*c i) δ)
    (herr : exp B*δ + e*ε ≤ 1/(U:ℝ)^4) :
    IdentityAt (↑(v*e):ZMod p) (exp B) (1/(U:ℝ)^4) K 0 u := by
  obtain ⟨C,err,hC,herr',hk⟩ := h
  have hM := hm.mono (div_le_self (exp_pos _).le (one_le_exp_iff.mpr hL))
  refine ⟨C,mv M c + err,hC,?_,?_⟩
  · intro i
    have he' : Quiet ((↑(v*e):ZMod p)*err i) (e*ε) := by
      rw [Nat.cast_mul,mul_comm (v:ZMod p),mul_assoc]
      exact Quiet.scale (herr' i) e
    rw [Transport.Small,Pi.add_apply,mul_add]
    exact ((Quiet.add (hM.small (v := (↑(v*e):ZMod p)) (e := c) hc hd i) he').mono herr)
  · rw [hk,zero_add]
    ac_rfl

#print axioms simultaneous
#print axioms eliminate

end Scales.Double.Transfer
