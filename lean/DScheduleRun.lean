import DScheduleRound

/-! Resolve in s+1 rounds, multiplying width losses and composing the
physical coordinates on the surviving points. -/
noncomputable section
namespace Scales.Double.Schedule
open Scales.Upper Real Finset Transport Transport.Walk Transfer
open scoped BigOperators Classical

open Delete
namespace Frame

variable {n p k H i s b N U : ℕ} {T R : Type} [Fintype T] [Nonempty T] [Fintype R]
  [Fact p.Prime] [NeZero n] [NeZero N]
  {d : Data n p k H T R} {C : Menu (Fin n) (ZMod p)} {u : Frame n}
  {o : Fin n → ZMod p} {v : ℕ} {E : Finset (Index N n)}
  {g : (Fin n → ZMod p) → ℝ} {pen : ℝ}

omit [NeZero n] [Fact p.Prime] in
lemma remaining (hi : i+s = n)
    (hc : ∀ j, (C j).card + (s+1)*u.Δ ≤ (n+1)*u.G) :
    i ≤ n ∧ ∀ j, (C j).card ≤ (n+1)*u.G :=
  ⟨by omega,fun j => le_trans (Nat.le_add_right _ _) (hc j)⟩

theorem loop (hd : u.Fits d b) (hi : i+s = n)
    (hc : ∀ j, (C j).card + (s+1)*u.Δ ≤ (n+1)*u.G)
    (hN : u.F^(s+2) ≤ log N) (hNp : N ≤ p)
    (h : Ready d C o v E (u.level i) s)
    (hg : ∀ y, |g y| ≤ 1) (hp : 2 ≤ pen) :
    ∃ (C' : Menu (Fin n) (ZMod p)) (U : ℕ) (_ : NeZero U)
      (o' : Fin n → ZMod p) (e : ℕ) (Z : Finset (Index U n)),
      C ≤ C' ∧ (∀ j, (C' j).card ≤ (C j).card + (s+1)*u.Δ) ∧
      0 < e ∧ e*U ≤ N ∧ log N / u.F^(s+1) ≤ log U ∧
      Resolved d C' o' (v*e) Z u.X ∧
      (∀ z ∈ Z, ∃ x ∈ E, physical o' (↑(v*e) : ZMod p) z = physical o v x) ∧
      payoff g o v E (pen*charge n (s+1)) ≤
        payoff g o' (v*e) Z pen + pen*charge n (s+1)*u.γ := by
  induction s generalizing i C N o v E with
  | zero =>
    obtain ⟨hi',hc'⟩ := remaining hi hc
    obtain ⟨C',U,hU,o',e,Z,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ :=
      single_round hd hi' hc' hN hNp h hg hp
    refine ⟨C',U,hU,o',e,Z,h₁,by simpa using h₂,h₃,h₄,by simpa using h₅,h₆,h₇,?_⟩
    obtain ⟨hp₁,hp₂⟩ := charge_step 0 hp u.positive.le
    simp only [charge,pow_zero,mul_one] at hp₁ hp₂
    apply (payoff_lower hp₁).trans
    apply h₈.trans
    apply add_le_add le_rfl
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (by linarith) u.positive.le)) hp₂
  | succ s ih =>
    obtain ⟨hi',hc'⟩ := remaining hi hc
    have hF := u.F1
    have hN' : u.F^2 ≤ log N := (pow_le_pow_right₀ hF (by omega)).trans hN
    let next := pen * charge n (s+1)
    have hpe : 2 ≤ next :=
      hp.trans (le_mul_of_one_le_right (by linarith) (charge_one _))
    obtain ⟨C₁,U,hU,o₁,e,Y,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ :=
      single_round hd hi' hc' hN' hNp h hg hpe
    have hroom (j : Fin n) : (C₁ j).card + (s+1)*u.Δ ≤ (n+1)*u.G := by
      have hcj := hc j
      rw [Nat.succ_mul] at hcj
      have := h₂ j
      omega
    have hsz : u.F^(s+2) ≤ log U := by
      apply le_trans _ h₅
      rw [le_div_iff₀ u.F0,← pow_succ]
      exact hN
    have hup : U ≤ p := (Nat.le_mul_of_pos_left _ h₃).trans (h₄.trans hNp)
    obtain ⟨C₂,W,hW,o₂,e',Z,ha,hb,he,hW',hl,hr,hz,hs⟩ :=
      ih (i:=i+1) (by omega) hroom hsz hup h₆
    refine ⟨C₂,W,hW,o₂,e*e',Z,h₁.trans ha,?_,Nat.mul_pos h₃ he,?_,?_,?_,?_,?_⟩
    · intro j
      rw [Nat.succ_mul]
      have := h₂ j
      have := hb j
      omega
    · rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ hW').trans h₄
    · rw [pow_succ',← div_div]
      exact le_trans (div_le_div_of_nonneg_right h₅ (by have := u.F0;positivity)) hl
    · rw [← Nat.mul_assoc]
      exact hr
    · intro z hz'
      obtain ⟨y,hy,heq⟩ := hz z hz'
      obtain ⟨x,hx,hxy⟩ := h₇ y hy
      rw [← Nat.mul_assoc]
      exact ⟨x,hx,heq.trans hxy⟩
    · obtain ⟨hp₁,hp₂⟩ := charge_step (s+1) hp u.positive.le
      rw [← Nat.mul_assoc]
      apply (payoff_lower hp₁).trans
      unfold next at h₈
      linarith only [h₈,hs,hp₂]

#print axioms loop

theorem make_stage (hd : u.Fits d b) :
    Stage d u.G (u.level 0) u.X u.D u.γ := by
  intro C N inst o v E g pen hc hN h hv hvp hg hp
  have hc' (j : Fin n) : (C j).card + (n+1)*u.Δ ≤ (n+1)*u.G := by
    change (C j).card + u.G ≤ (n+1)*u.G
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (hc j) _
  have hN' : u.F^(n+2) ≤ log N := by
    unfold D at hN
    rw [← pow_mul] at hN
    exact le_trans (pow_le_pow_right₀ u.F1 (by omega)) hN
  have hNp := (Nat.le_mul_of_pos_left _ hv).trans hvp
  obtain ⟨C',U,hU,o',e,Z,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ :=
    loop hd (by rw [zero_add] : 0+n=n) hc' hN' hNp h hg hp
  refine ⟨C',U,hU,o',e,Z,h₁,h₂,h₃,h₄,h₅,h₆,h₇,?_⟩
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hle : pen*charge n (n+1) ≤ pen * factor n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.le_succ _)) (by linarith)
  exact (payoff_lower hle).trans (h₈.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle u.positive.le)))

#print axioms make_stage

end Frame
end Scales.Double.Schedule
