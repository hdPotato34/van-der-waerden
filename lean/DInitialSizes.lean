import DInitialRank
import DInitialBounds
import DOrderBox
import DEntPrepCost

/-! Initial numerical parameters. A common intermediate power of M
dominates n+2, M and 1/α, so the fixed powers below do not cost a stage. -/
noncomputable section
namespace Scales.Double.Initial
open Real Entropy Records

set_option exponentiation.threshold 1024

variable {n : ℕ} {M α : ℝ}

private theorem start_power (n : ℕ) (hM : 2 ≤ M) :
    (n:ℝ)+2 ≤ M^(n+2) ∧ M ≤ M^(n+2) := by
  have hn : n+2 ≤ 2^(n+2) := Nat.lt_two_pow_self.le
  exact ⟨le_trans (by exact_mod_cast hn : (n:ℝ)+2 ≤ (2:ℝ)^(n+2))
    (pow_le_pow_left₀ (by norm_num) hM _),le_self_pow₀ (by linarith) (by omega)⟩

private theorem room (hM : 2 ≤ M) {j : ℕ} (hj : j ≤ (n+2)^24) :
    (M^(n+2))^j ≤ Order.cost 25 n M := by
  rw [Order.cost,← pow_mul,pow_succ' (n+2) 24]
  exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ hj)

private theorem small_room (hn : 1 ≤ n) : 107 ≤ (n+2)^24 :=
  le_trans (by decide : 107 ≤ 3^5) ((Nat.pow_le_pow_left (by omega : 3 ≤ n+2) 5).trans
    (Nat.pow_le_pow_right (by omega) (by decide)))

theorem small_sizes (hn : 1 ≤ n) (hM : 2 ≤ M) (hα : 0 < α) (hαM : 1/α ≤ M) :
    ∃ r k : ℕ, rankBound M α ≤ r ∧ 1 ≤ r ∧ (r:ℝ) ≤ Order.cost 25 n M ∧
      (k:ℝ) ≤ Order.cost 25 n M ∧ 2*(n:ℝ)*r / ((k:ℝ)+1) ≤ α/8 := by
  let Y := M^(n+2)
  obtain ⟨hnY,hMY⟩ := start_power n hM
  have hY : 2 ≤ Y := hM.trans hMY
  have hY0 : 0 < Y := by linarith only [hY]
  have hn' : (n:ℝ) ≤ Y := by linarith only [show (n:ℝ)+2 ≤ Y from hnY]
  let r := rankBound M α+1
  let k := ⌈16*(n:ℝ)*r*(1/α)⌉₊
  have hr : (r:ℝ) ≤ Y^100 := by
    apply le_trans _ (pow_le_pow_left₀ (by linarith) hMY 100)
    unfold r
    push_cast
    linarith [rank_polynomial hM hα hαM]
  refine ⟨r,k,Nat.le_succ _,Nat.succ_pos _,hr.trans (room hM (by
    exact le_trans (by decide : 100 ≤ 107) (small_room hn))),?_,?_⟩
  · have hh : 16*(n:ℝ)*r*(1/α) ≤ 16*Y*Y^100*Y := by
      have ha : 1/α ≤ Y := hαM.trans hMY
      gcongr
    apply le_trans _ (room hM (small_room hn))
    have h1 : 1 ≤ Y^102 := one_le_pow₀ (by linarith only [hY])
    calc
      (k:ℝ) ≤ 17*Y^102 := by
        unfold k
        linarith only [hh,h1,Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*(n:ℝ)*r*(1/α))]
      _ ≤ Y^5*Y^102 := mul_le_mul_of_nonneg_right
        (le_trans (by norm_num : (17:ℝ) ≤ 2^5) (pow_le_pow_left₀ (by norm_num) hY _))
        (by positivity)
      _ = Y^107 := (pow_add _ 5 102).symm
  · have hh : 16*(n:ℝ)*r*(1/α) ≤ k := Nat.le_ceil _
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hα] at hh
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hh,hα]

private theorem loss_room (n : ℕ) : 5 + 11*((n+2)*(n+1)) ≤ (n+2)^24 := by
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n+2) (by decide : 4+2 ≤ 24))
  rw [pow_add]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 4))
  ring_nf
  omega

private theorem close_loss {X : ℝ} (hn : 1 ≤ n) (hα : 0 < α)
    (hh : 8*((n:ℝ)+2)*(1/α)*Schedule.factor n ^ (n+1) ≤ X) :
    ((n:ℝ)+2)*penalty n (n+1)*(1/X) ≤ α/4 := by
  have hx : 0 < X := lt_of_lt_of_le (by
    unfold Schedule.factor
    positivity) hh
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hx (by norm_num),penalty]
  rw [show 8*((n:ℝ)+2)*(1/α)*Schedule.factor n ^ (n+1) =
      (8*((n:ℝ)+2)*Schedule.factor n ^ (n+1))/α by ring,div_le_iff₀ hα] at hh
  linarith only [hh]

theorem initial_loss (hn : 1 ≤ n) (hM : 2 ≤ M) (hα : 0 < α) (hαM : 1/α ≤ M) :
    ((n:ℝ)+2)*penalty n (n+1)*(1/Order.cost 25 n M) ≤ α/4 := by
  let Y := M^(n+2)
  obtain ⟨hnY,hMY⟩ := start_power n hM
  have hY : 2 ≤ Y := hM.trans hMY
  have hY0 : 0 < Y := by linarith only [hY]
  have hm0 : 0 < M := by linarith only [hM]
  have h8 : 8 ≤ Y^3 := le_trans (by norm_num : (8:ℝ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num) hY _)
  have h10 : 1000 ≤ Y^10 :=
    le_trans (by norm_num : (1000:ℝ) ≤ 2^10) (pow_le_pow_left₀ (by norm_num) hY _)
  have hhead : 8*((n:ℝ)+2)*(1/α) ≤ Y^5 := by
    rw [show Y^5 = Y^3 * Y * Y by ring]
    exact mul_le_mul (mul_le_mul h8 hnY (by positivity) (by positivity)) (hαM.trans hMY)
      (by positivity) (by positivity)
  have hf : Schedule.factor n ^ (n+1) ≤ Y^(11*((n+2)*(n+1))) := by
    rw [Schedule.factor,← pow_mul,pow_mul Y]
    apply pow_le_pow_left₀ (by positivity)
    rw [pow_succ]
    exact mul_le_mul h10 (by linarith only [show (n:ℝ)+2 ≤ Y from hnY]) (by positivity)
      (by positivity)
  have hh := (mul_le_mul hhead hf (by unfold Schedule.factor; positivity) (by positivity)).trans
    (by rw [← pow_add]; exact room hM (loss_room n) :
      Y^5 * Y^(11*((n+2)*(n+1))) ≤ Order.cost 25 n M)
  exact close_loss hn hα hh

theorem level_lower (hM : 2 ≤ M) (hα : 0 < α) (hα' : α ≤ 1/4) :
    2 ≤ 4*level M α := by
  have hl : 0 ≤ log (100/α) := log_nonneg ((one_le_div hα).mpr (by linarith))
  unfold level
  linarith

theorem record_size (hn : 1 ≤ n) (hM : 2 ≤ M) (hα : 0 < α) (hα' : α ≤ 1/4)
    (hαM : 1/α ≤ M) :
    1 ≤ prepCost n M (4*level M α) α ∧
      prepCost n M (4*level M α) α ≤ Order.cost 25 n M := by
  have hl : 4*level M α ≤ 404*M := by
    unfold level
    have h1 := log_le_sub_one_of_pos (show 0 < 100/α by positivity)
    linarith [show 100/α = 100*(1/α) by ring]
  have hb : 1 ≤ 2+M+4*level M α+1/α := by
    linarith [level_lower hM hα hα',one_div_pos.mpr hα]
  have hh : 407 ≤ M^9 :=
    le_trans (by norm_num : (407:ℝ) ≤ 2^9) (pow_le_pow_left₀ (by norm_num) hM _)
  have hu : 2+M+4*level M α+1/α ≤ M^10 := by
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ M by linarith),hl,hαM,hM]
  refine ⟨one_le_pow₀ hb,(pow_le_pow_left₀ (zero_le_one.trans hb) hu _).trans ?_⟩
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by linarith)
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n+2) (by decide : 3+16 ≤ 25))
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (le_trans (by decide : 10 ≤ 3^3)
    (Nat.pow_le_pow_left (by omega) _))

#print axioms small_sizes
#print axioms initial_loss
#print axioms record_size
end Scales.Double.Initial
