import DInitialStart

/-! Assemble the abstract box theorem from the common records, joint ranks
and the stage theorem. The payoff can be any real function of norm ≤ 1. -/
noncomputable section
namespace Scales.Double.Initial
open Transfer Transport Transport.Walk Delete Finset Real
open scoped Classical BigOperators

variable {n p k H r G : ℕ} {B α L Ltop D γ η X : ℝ}
local notation "F" => ZMod p
local notation "Pt" => Fin n → F

theorem start_payoff [NeZero p] {g : (Pt) → ℝ} {E Z : Finset (Pt)}
    (hn : 1 ≤ n) (hg : ∀ x, |g x| ≤ 1)
    (he : (E.card:ℝ) ≤ α/4 * Fintype.card (Pt))
    (hz : (omitted Z:ℝ)/Fintype.card (Index p n) ≤ γ) :
    (𝔼 x, g x) ≤ payoff (marked E g) 0 1 Z (penalty n (n+1)) +
      penalty n (n+1)*γ + α/2 := by
  apply (marked_mean hg he).trans
  unfold payoff
  simp only [origin,mul_div_assoc]
  have hp : 0 ≤ penalty n (n+1) := le_trans (by norm_num) (penalty_ge hn _)
  linarith [mul_le_mul_of_nonneg_left hz hp]

theorem box [Fact p.Prime] {Λ : (Pt) → Finset F}
    (hn : 1 ≤ n) (hb : Bounds n p r k H G α B L Ltop D γ η X)
    (hst : Stages n p r k H G L Ltop D γ η) (hc : Almost Λ B α)
    (hg : GridBound Λ r k) (hs : ∀ y, DimLE (Λ y) r) : Order.BoxPayoff Λ α X := by
  obtain ⟨A,E,hA,hstable,hr,he,hspan⟩ := thin hc hg hs hb.deletion
  obtain ⟨d,Z,hd,hb',hη,hv,hz,hgood⟩ := select hb hA hstable hr
  intro g hg'
  have hD1 : 1 ≤ D := le_trans (by norm_num) hb.shrink
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  have hsize : D^(n+1+2) ≤ log p :=
    (pow_le_pow_right₀ hD1 (by omega : n+1+2 ≤ n+4)).trans hb.size
  obtain ⟨W,hW,a,u,T,hu,hup,hw,hw',hsmall,hscore⟩ :=
    run d hn hb.shrink hb.loss hv (hst d hb' hη) (marked E g) (marked_unit E hg')
      le_rfl (emptyMenu n p) 0 Z (by simp [emptyMenu]) (Nat.zero_lt_one)
      (by simp) hsize hgood (fun _ _ => pending_start)
  refine ⟨a,u,W,hW,hu,hup,?_,?_⟩
  · have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast NeZero.pos p
    exact (div_le_div_of_nonneg_left (log_nonneg hp1) (by positivity) hb.width).trans hw'
  · have hc' := cut_payoff (v := u) Λ a E T hg' (by
      intro z hz' hy
      apply arc_root d _ _ _ _ (NeZero.pos _) ((le_self_pow₀ hD1 (by decide)).trans hw)
        hb.tolerance (hsmall z hz')
      · rw [hd]
        exact hr _
      · rw [hd]
        exact hspan _ hy)
    have hf := start_payoff hn hg' he hz
    have hα : 0 ≤ α := by
      have := hb.deletion
      linarith [show 0 ≤ (2 * n * r : ℝ) / ((k:ℝ) + 1) by positivity]
    push_cast at hscore
    linarith [hb.score]

#print axioms box
end Scales.Double.Initial
