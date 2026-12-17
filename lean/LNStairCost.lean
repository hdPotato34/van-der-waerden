import LNNear
import WordFloor

/-! A common budget for one staircase word and all its possible cuts. -/
namespace Scales.Convolution.Num
open Real Finset

def stairCost (j k : ℕ) : ℕ :=
  Scales.Word.size k 2 k ^ 2 *
    cost k (m j (2*j^4)) (B j (2*j^4)) (H j (2*j^4)) (w j) (2*j^4)

def testCost (u : ℕ) : ℕ :=
  (u+1) * (K (u+3)+1) * ∏ j ∈ Icc 65536 (u+1), stairCost j (K (u+3))

theorem stairCost_pos (j k : ℕ) : 0 < stairCost j k := by
  unfold stairCost Scales.Word.size cost
  dsimp only
  positivity

theorem testCost_pos (u : ℕ) : 0 < testCost u :=
  Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    (prod_pos fun _ _ => stairCost_pos _ _)

theorem stair_size {k : ℕ} (hk : 2 ≤ k) :
    Scales.Word.size k 2 k ^ 2 ≤ k^14 := by
  have h23 : k^2 ≤ k^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : 1 ≤ k^3 := pow_pos (by omega : 0 < k) _
  have h : Scales.Word.size k 2 k ≤ 7*k^3 := by
    unfold Scales.Word.size
    rw [show 2*(k*(k*(2*k+1)))+1 = 4*k^3+2*k^2+1 by ring]
    omega
  have h' : 7 ≤ k^4 := le_trans (by decide : 7 ≤ 2^4) (Nat.pow_le_pow_left hk _)
  exact (Nat.pow_le_pow_left (h.trans (Nat.mul_le_mul_right _ h')) _).trans
    (le_of_eq (by ring))

theorem stairCost_log {j k u : ℕ} (hj : 65536 ≤ j) (hju : j ≤ u+1)
    (hk : 2 ≤ k) :
    log (stairCost j k : ℝ) ≤ 16 * (1+log k) * (K (u+1):ℝ) := by
  let a := Scales.Word.size k 2 k ^ 2
  let c := cost k (m j (2*j^4)) (B j (2*j^4)) (H j (2*j^4)) (w j) (2*j^4)
  have ha : 0 < a := by unfold a Scales.Word.size; positivity
  have hc : 0 < c := by unfold c cost; dsimp only; positivity
  have ha' := log_le_log (show 0 < (a:ℝ) by positivity)
    (show (a:ℝ) ≤ (k:ℝ)^14 by exact_mod_cast stair_size hk)
  rw [log_pow] at ha'
  have hK : 1 ≤ (K (u+1):ℝ) := by exact_mod_cast K_pos _
  have he : (2:ℝ)^(E j) ≤ K (u+1) := by
    have he' : E j ≤ 6*j^8 := Nat.sub_le _ _
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) he').trans (K_mono hju)
  have hc' : log c ≤ (1+log k) * (K (u+1):ℝ) :=
    (log_cost_all hj le_rfl hk).trans
      (mul_le_mul_of_nonneg_left he (add_nonneg zero_le_one (log_natCast_nonneg _)))
  change log (↑(a*c:ℕ):ℝ) ≤ _
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
  have hlog := log_natCast_nonneg k
  have hsum := le_mul_of_one_le_right hlog hK
  norm_num at ha'
  linarith

end Scales.Convolution.Num
