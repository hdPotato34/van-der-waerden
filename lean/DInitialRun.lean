import DInitialPending
import DInitialBounds

/-! Run one full stage per remaining depth. Only the menu size and width
need to be carried between stages in addition to the phase implication. -/
noncomputable section
namespace Scales.Double.Initial
open Transfer Transport Delete Finset Real Schedule
open scoped Classical BigOperators

variable {n p k H N j v G : ℕ} {R : Type}
local notation "F" => ZMod p
local notation "Pt" => Fin n → F

theorem factor_ge (hn : 1 ≤ n) : 1 ≤ factor n := by
  apply one_le_pow₀
  have h : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

theorem penalty_ge (hn : 1 ≤ n) (j : ℕ) : 2 ≤ penalty n j :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (factor_ge hn))

theorem penalty_succ (n j : ℕ) : penalty n (j+1) = penalty n j * factor n := by
  rw [penalty,penalty,pow_succ,mul_assoc]

theorem run [NeZero p] [Fintype R] (d : Base n p k H R) {L Ltop D γ : ℝ}
    (hn : 1 ≤ n) (hD : 2 ≤ D) (hγ : 0 ≤ γ) (hd : Described d.V L)
    (hs : ∀ C : Menu (Fin n) F, (∀ i, (C i).card ≤ n*G) → Stage (d.tasks C) G L Ltop D γ)
    (g : (Pt) → ℝ) (hg : ∀ y, |g y| ≤ 1) (hj : j ≤ n+1)
    [NeZero N] (C : Menu (Fin n) F) (o : Pt) (E : Finset (Index N n))
    (hc : ∀ i, (C i).card ≤ (n+1-j)*G)
    (hv : 0 < v) (hvp : v*N ≤ p) (hw : D^(j+2) ≤ log N)
    (hgood : ∀ x ∈ E, AllGood d.D d.A d.b d.η C (physical o v x))
    (hpend : ∀ x ∈ E, Pending d C j v N (physical o v x) Ltop) :
    ∃ (W : ℕ) (_ : NeZero W) (a : Pt) (u : ℕ) (Z : Finset (Index W n)),
      0 < u ∧ u*W ≤ p ∧ D^2 ≤ log W ∧ log N / D^j ≤ log W ∧
      (∀ z ∈ Z, ∀ r, Small (u:F) (d.V (root n p) (physical a u z) r)
        (tol Ltop (n+1) W)) ∧
      payoff g o v E (penalty n j) ≤
        payoff g a u Z 2 + j * penalty n (n+1) * γ := by
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  induction j generalizing N v C o E with
  | zero =>
    refine ⟨N,inferInstance,o,v,E,hv,hvp,hw,by simp,?_,by simp [penalty]⟩
    intro x hx
    exact (hpend x hx).finish (NeZero.pos _)
  | succ j ih =>
    have hm : ∀ i, (C i).card ≤ n * G :=
      fun i => (hc i).trans (Nat.mul_le_mul_right _ (by omega))
    have hw' : D^2 ≤ log N :=
      (pow_le_pow_right₀ hD1 (by omega : 2 ≤ j+1+2)).trans hw
    obtain ⟨C',U,hU,o',e,Z,_,hc',he,he',hu,hr,heq,hpay⟩ :=
      hs C hm C N o v E g (penalty n j) hm hw' (d.ready C o v E hd hgood)
        hv hvp hg (penalty_ge hn j)
    have hsize : D^(j+2) ≤ log U := by
      apply le_trans _ hu
      rw [le_div_iff₀ hD0,← pow_succ,show j+2+1=j+1+2 by omega]
      exact hw
    have hsub : ∀ i, (C' i).card ≤ (n+1-j)*G := by
      intro i
      apply (hc' i).trans
      rw [show n+1-j=n+1-(j+1)+1 by omega,Nat.succ_mul]
      exact Nat.add_le_add_right (hc i) _
    have hp' : ∀ z ∈ Z, Pending d C' j (v*e) U (physical o' (↑(v*e):F) z) Ltop := by
      intro z hz
      obtain ⟨x,hx,heq'⟩ := heq z hz
      have hp := hpend x hx
      rw [← heq'] at hp
      exact hp.advance (NeZero.pos _) he' (fun a ha => hr.finish ⟨a,ha⟩ z hz)
    have hv' : v*e*U ≤ p := by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ he').trans hvp
    obtain ⟨W,hW,a,u,T,h1,h2,h3,h4,h5,h6⟩ :=
      ih (by omega) C' o' Z hsub (Nat.mul_pos hv he) hv' hsize hr.good hp'
    refine ⟨W,hW,a,u,T,h1,h2,h3,?_,h5,?_⟩
    · rw [pow_succ',← div_div]
      exact (div_le_div_of_nonneg_right hu (by positivity)).trans h4
    · rw [← penalty_succ] at hpay
      have ht : penalty n (j+1) * γ ≤ penalty n (n+1) * γ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (factor_ge hn) hj) (by norm_num)) hγ
      push_cast
      linarith

#print axioms run
end Scales.Double.Initial
