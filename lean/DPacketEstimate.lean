import DPacketStep

/-! Closure of the good-input recurrence and averaging with an external law. -/
noncomputable section
namespace Scales.Double.Delete
open Finset Function
open scoped Classical BigOperators

theorem close_step (s n : ℕ) (L η z : ℝ) (hs : 1 ≤ s) (hn : s ≤ n)
    (hL : 1 ≤ L) (hη : 0 < η) (hη' : η ≤ 1) (hz : 0 ≤ z) :
    200*s*L^s*z + s*(L^3+L/η)*((1000*n*L^4/η)^(s-1)*z) ≤
      (1000*n*L^4/η)^s*z := by
  let Q := 1000*n*L^4/η
  have hL0 : 0 ≤ L := by linarith
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hn' : (s : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : L ≤ L^4 := by simpa using pow_le_pow_right₀ hL (show 1 ≤ 4 by norm_num)
  have h3 := pow_le_pow_right₀ hL (show 3 ≤ 4 by norm_num)
  have ha : (s : ℝ)*L ≤ n*L^4 := mul_le_mul hn' h1 hL0 (by positivity)
  have hb : (s : ℝ)*L^3 ≤ n*L^4 := mul_le_mul hn' h3 (by positivity) (by positivity)
  have hc : (n : ℝ)*L^4 ≤ n*L^4/η := by
    rw [le_div_iff₀ hη]
    exact mul_le_of_le_one_right (by positivity) hη'
  have hd : (s : ℝ)*(L/η) ≤ n*L^4/η := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ha hη.le
  have he : L ≤ (s : ℝ)*L := le_mul_of_one_le_left hL0 hs'
  have he' : 200*s*L + s*(L^3+L/η) ≤ Q := by
    unfold Q
    rw [mul_add,show 1000*(n:ℝ)*L^4/η = 1000*(n*L^4/η) by ring]
    linarith
  have hq : L ≤ Q := by
    unfold Q
    rw [show 1000*(n:ℝ)*L^4/η = 1000*(n*L^4/η) by ring]
    linarith
  have hpow (a : ℝ) : a^s = a*a^(s-1) := by
    conv => lhs; rw [← Nat.add_sub_of_le hs]
    rw [Nat.add_comm,pow_succ,mul_comm]
  calc
    _ ≤ 200*s*(L*Q^(s-1))*z + s*(L^3+L/η)*(Q^(s-1)*z) := by
      refine add_le_add ?_ le_rfl
      apply mul_le_mul_of_nonneg_right _ hz
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hpow L]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hq _) hL0
    _ = (200*s*L + s*(L^3+L/η)) * (Q^(s-1)*z) := by ring
    _ ≤ Q * (Q^(s-1)*z) := mul_le_mul_of_nonneg_right he'
      (mul_nonneg (pow_nonneg (hL0.trans hq) _) hz)
    _ = _ := by rw [← mul_assoc,← hpow]

variable {I G : Type} [DecidableEq I] [AddCommGroup G] [DecidableEq G]
  [Fintype G] [Fintype I] {k R : ℕ} {η : ℝ} {D : (I → G) → Finset G}

theorem good_bound (h : Stable D k) (hr : ∀ t, (D t).card ≤ R)
    (hη : 0 < η) (hη' : η ≤ 1) (H : ℕ) (S : Finset I) (t : I → G) :
    miss (fun A : Offsets I G k H => Good D A (cost R k) η S t) ≤
      (1000 * Fintype.card I * (ell k H : ℝ)^4 / η)^S.card * (1/2)^H := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp [miss,good_empty,reject]
    have hl : (1 : ℝ) ≤ ell k H := by exact_mod_cast Nat.le_add_right 1 _
    apply le_trans _ (close_step S.card (Fintype.card I) _ η ((1/2)^H)
      (card_pos.mpr hs) (card_le_univ _) hl hη hη' (by positivity))
    apply good_step h hr hη
    intro i hi u
    simpa only [card_erase_of_mem hi] using ih _ (erase_ssubset hi) u

theorem good_weighted (h : Stable D k) (hr : ∀ t, (D t).card ≤ R)
    (hη : 0 < η) (hη' : η ≤ 1) (H : ℕ) (S : Finset I)
    (w : (I → G) → ℝ) (hw : ∀ t, 0 ≤ w t) (hw' : ∑ t, w t = 1) :
    (𝔼 A : Offsets I G k H, ∑ t, w t * reject (Good D A (cost R k) η S t)) ≤
      (1000 * Fintype.card I * (ell k H : ℝ)^4 / η)^S.card * (1/2)^H := by
  rw [expect_sum_comm]
  simp only [← mul_expect]
  apply le_trans (sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (good_bound h hr hη hη' H S t) (hw t))
  rw [← sum_mul,hw',one_mul]

#print axioms good_bound
#print axioms good_weighted

end Scales.Double.Delete
