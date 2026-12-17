import DScheduleFrame

/-! Control the number of proposals, bridges and records in one round. -/
noncomputable section
namespace Scales.Double.Schedule
open Scales.Upper Real Finset Transport Transport.Walk Transfer
open scoped BigOperators Classical

open Delete Records
namespace Frame
variable {n k H p q ρ b : ℕ} {L : ℝ} (u : Frame n)

theorem seed (hL : 1 ≤ L) :
    0 ≤ seedLog n L ∧ seedLog n L ≤ 3*u.S*L := by
  rw [seedLog,sigma,log_div (by norm_num) (exp_pos _).ne',log_exp,neg_mul,sub_neg_eq_add]
  have h1 := u.c4
  have h := mul_le_mul_of_nonneg_right u.pow_two (by linarith : 0 ≤ L+1)
  constructor
  · exact add_nonneg (log_nonneg (by norm_num)) (by positivity)
  · nlinarith [log_le_self (by norm_num : (0:ℝ) ≤ 4)]

theorem log_inputs (h : 0 < q) (hq : (q:ℝ) ≤ u.X) :
    log (100*q/u.γ) ≤ 3*u.S := by
  have hg := u.positive
  rw [div_eq_mul_one_div, log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity)]
  linarith [log_le_self (by norm_num : (0:ℝ) ≤ 100), u.c100,
    (log_le_log (by positivity) hq).trans u.budget, log_le_self
    (by positivity : 0 ≤ 1/u.γ),u.reciprocal]

theorem steps (hL : 1 ≤ L) (h : 0 < q) (hq : (q:ℝ) ≤ u.X) :
    100*(n:ℝ)*(1+seedLog n L+log (100*q/u.γ)) ≤ u.tries L := by
  have hS := u.S0
  have h1 : 1+seedLog n L+log (100*q/u.γ) ≤ 7*u.S*L := by
    nlinarith [(u.seed hL).2,u.log_inputs h hq,u.S1]
  apply le_trans _ (Nat.le_ceil _)
  have hu := u.S1
  have hv := u.c100
  have hw := u.nle
  calc
    _ ≤ u.S*u.S*(u.S*u.S*L) := by
      have ha := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 100*(n:ℝ))
      apply le_trans ha
      have h7 : 7 ≤ u.S := by linarith
      gcongr
    _ ≤ _ := by
      rw [show u.S*u.S*(u.S*u.S*L) = u.S^4*L by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu (by norm_num)) (by positivity)

theorem trials (hL : 1 ≤ L) (hA : L ≤ u.A) (h : 0 < q) (hq : (q:ℝ) ≤ u.X) :
    10*log (100*q*(u.tries L:ℝ)*u.X/u.γ) ≤ u.tries L := by
  have hg := u.positive
  have hX := u.X0
  have ht : (0:ℝ) < u.tries L := by exact_mod_cast u.tries_pos hL
  have he : log (100*q*(u.tries L:ℝ)*u.X/u.γ) ≤ 5*u.S := by
    rw [show 100*q*(u.tries L:ℝ)*u.X/u.γ = (100*q/u.γ)*(u.tries L:ℝ)*u.X by ring,
        log_mul (by positivity) hX.ne',log_mul (by positivity) ht.ne']
    linarith [u.log_inputs h hq,(log_le_log ht (u.tries_X hL hA)).trans u.budget,u.budget]
  have hS := u.S0
  apply le_trans _ (Nat.le_ceil _)
  calc
    _ ≤ 50*u.S := by linarith
    _ ≤ u.S*u.S := mul_le_mul_of_nonneg_right (by linarith [u.large]) hS.le
    _ ≤ _ := by
      rw [← sq]
      exact (pow_le_pow_right₀ u.S1 (by norm_num : (2:ℕ)≤5)).trans
        (le_mul_of_one_le_right (by positivity) hL)

theorem failure (hL : 1 ≤ L) (hA : L ≤ u.A) (hq : (q:ℝ) ≤ u.X) :
    1000*q*(u.tries L:ℝ)^2*u.X*u.tries L*u.η ≤ u.γ := by
  have h := u.stable
  have hx := u.X0
  have hg := u.positive
  have hm := u.tries_X hL hA
  have hq' := u.c1000.trans u.SX
  have hr := u.reciprocal.trans u.SX
  rw [← div_le_one hg,div_eq_mul_one_div]
  calc
    _ ≤ 1000*q*(u.tries L:ℝ)^2*u.X*u.tries L*u.η*u.X := by gcongr
    _ ≤ u.X*u.X*u.X^2*u.X*u.X*u.η*u.X := by gcongr
    _ = u.X^7*u.η := by ring
    _ ≤ 1 := le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ u.X1 (by norm_num : (7:ℕ) ≤ 10)) h) u.rare

theorem front {C : Menu (Fin n) (ZMod p)}
    (hc : ∀ i, (C i).card ≤ (n+1)*u.G) (h : 0 < q) (hq : (q:ℝ) ≤ u.X)
    (he : (ell k H:ℝ) ≤ u.S) (hL : 2 ≤ L) (hA : L ≤ u.A) :
    Front C k H q (u.tries L) (u.tries L) L u.X u.γ u.η := by
  have h1 : 1 ≤ L := by linarith
  exact ⟨hL,u.quarter,u.positive,by linarith [u.quarter],u.stable,u.X0,
    (u.seed h1).1, u.tries_pos h1,u.steps h1 h hq,u.trials h1 hA h hq,
    u.card_le h1 hA he _ hc,u.failure h1 hA hq⟩

#print axioms front

lemma grow {x y : ℝ} (hu : 2 ≤ u.S) (hy : 0 ≤ y) (hx : x ≤ y) :
    x+y ≤ u.S*y := by nlinarith

theorem transport_cost (hρ : (ρ:ℝ) ≤ u.S) (hb : 1 ≤ b) (hb' : (b:ℝ) ≤ u.S)
    (hL : 1 ≤ L) :
    Transport.budget ρ (u.tries L) b L ≤ u.S^14*L := by
  have hs := u.S0
  have hs1 := u.S1
  have h₂ := u.c2
  have hk : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have hw : 0 ≤ log (2*b) := log_nonneg (by linarith)
  have hlog : log (2*b) ≤ u.S^2 := by
    exact (log_le_self (by positivity)).trans (by nlinarith)
  have ht : 100*(1+(ρ:ℝ))^2 ≤ u.S^5 := by
    have h1 : 1+(ρ:ℝ) ≤ u.S^2 := by nlinarith
    have := u.c100
    rw [show u.S^5 = u.S*(u.S^2)^2 by ring]
    gcongr
  have hw' : (u.tries L:ℝ)*log (2*b) ≤ u.S^8*L := by
    rw [show u.S^8*L = u.S^6*L*u.S^2 by ring]
    exact mul_le_mul (u.tries_le hL) hlog hw (by positivity)
  have hsec : L+1+(u.tries L:ℝ)*log (2*b) ≤ u.S^9*L := by
    have h1 : 2 ≤ u.S^8 := h₂.trans (le_self_pow₀ hs1 (by norm_num))
    have h2 : L+1 ≤ u.S^8*L := by nlinarith
    apply le_trans (add_le_add le_rfl hw')
    rw [show u.S^9*L=u.S*(u.S^8*L) by ring]
    exact u.grow h₂ (by positivity) h2
  unfold Transport.budget
  rw [show u.S^14*L=u.S^5*(u.S^9*L) by ring]
  exact mul_le_mul ht hsec (by positivity) (by positivity)


end Frame
end Scales.Double.Schedule
