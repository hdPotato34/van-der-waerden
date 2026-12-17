import WeylDegree
import WeylRemove

/-! An inverse estimate for a single monomial. Each induction step
uses one difference, the inverse estimate one degree lower, then the
linear return lemma to remove the new variable. -/

noncomputable section
namespace Scales.Upper.Weyl
open Finset

def cap (k : ℕ) (B : ℝ) := B^(2^(4*k) : ℕ)

theorem cap_succ (k : ℕ) (B : ℝ) : cap (k+1) B = (cap k (B^2))^8 := by
  unfold cap
  rw [← pow_mul, ← pow_mul, Nat.mul_add, Nat.mul_one, pow_add]
  congr 1
  ring

theorem cap_base (k : ℕ) {B : ℝ} (hB : 4 ≤ B) : B ≤ cap k B := by
  simpa [cap] using (pow_le_pow_right₀ (show 1 ≤ B by linarith)
    (show 1 ≤ (2^(4*k) : ℕ) by exact Nat.one_le_two_pow))

theorem cap_degree (k : ℕ) {B : ℝ} (hB : 4 ≤ B) : ((k+1:ℕ) : ℝ) ≤ cap k B := by
  induction k generalizing B with
  | zero => simpa [cap] using (show 1 ≤ B by linarith)
  | succ k ih =>
    have hh : 4 ≤ B^2 := by nlinarith
    have h := hh.trans (cap_base k hh)
    rw [cap_succ]
    push_cast
    have h2 : cap k (B^2)^2 ≤ cap k (B^2)^8 :=
      pow_le_pow_right₀ (by linarith) (by decide)
    have h1 := ih hh
    push_cast at h1
    nlinarith

/-- The induction uses a partial sum over [1,N] with a fixed larger
reference length M, so no renormalization is needed after differencing. -/
theorem inverse {k M N : ℕ} {B θ : ℝ} {P : ℕ → ℝ}
    (hk : 1 ≤ k) (hB : 4 ≤ B) (hM : cap k B ≤ (M:ℝ)) (hN : N ≤ M)
    (hp : Leading k P θ) (hs : (4/B)*M ≤ ‖expSum P N‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ cap k B ∧
      ∃ a : ℤ, |(q:ℝ)*θ-a| ≤ cap k B/(M:ℝ)^k := by
  induction k, hk using Nat.le_induction generalizing B P N θ with
  | base =>
    have hb := cap_base 1 hB
    have hb0 : 0 < B := by linarith
    have hm : (0:ℝ) < M := (hb0.trans_le hb).trans_le hM
    refine ⟨1, le_rfl, by simp; linarith, round θ, ?_⟩
    rw [Nat.cast_one, one_mul, pow_one, le_div_iff₀ hm]
    have he := (mul_le_mul_of_nonneg_left hs (abs_nonneg (θ-round θ))).trans (hp.linear N)
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hb0] at he
    linarith [mul_nonneg (abs_nonneg (θ-round θ)) hm.le]
  | succ k hk ih =>
    let H := cap k (B^2)
    have hb0 : 0 < B := by linarith
    have h2 : 4 ≤ B^2 := by nlinarith
    have hH : 4 ≤ H := h2.trans (cap_base _ h2)
    have hH0 : 0 < H := by linarith
    rw [cap_succ] at hM ⊢
    have hm : (0:ℝ) < M := lt_of_lt_of_le (pow_pos hH0 8) hM
    have hm' : 0 < M := by exact_mod_cast hm
    have ht := many_shifts hN hm' (by positivity : 0 < 4/B) hs
    rw [show (4/B)^2/4 = 4/B^2 by field_simp] at ht
    let S := (range N).filter (fun h => (4/B^2)*M ≤ ‖expSum (diff P h) (N-h)‖)
    have hden : (2/H)*M ≤ (S.card:ℝ) := by
      apply le_trans _ ht
      apply mul_le_mul_of_nonneg_right _ hm.le
      rw [div_le_div_iff₀ hH0 (by positivity)]
      have : B^2 ≤ H := cap_base _ h2
      linarith
    have hsub : S ⊆ range M := (filter_subset _ _).trans (range_mono hN)
    have hm1 : H ≤ M := (le_self_pow₀ (by linarith) (by decide : (8:ℕ) ≠ 0)).trans hM
    obtain ⟨l,hl,hL,a,ha⟩ := remove_shift (θ := θ*(k+1:ℕ)) hk hH hM hden hsub
      (fun h hh => ih h2 hm1 ((Nat.sub_le N h).trans hN) (hp h) (mem_filter.mp hh).2)
    have hmon (i : ℕ) (hi : i ≤ 8) : H^i ≤ H^8 := pow_le_pow_right₀ (by linarith) hi
    refine ⟨l*(k+1), Nat.mul_pos hl (Nat.succ_pos _), ?_, a, ?_⟩
    · rw [Nat.cast_mul]
      exact (mul_le_mul hL (cap_degree k h2) (by positivity) (pow_nonneg hH0.le _)).trans
        (by rw [← pow_succ]; exact hmon 6 (by decide))
    · rw [Nat.cast_mul, mul_assoc, mul_comm ((k+1:ℕ):ℝ)]
      exact ha.trans (div_le_div_of_nonneg_right (hmon 5 (by decide)) (by positivity))

theorem scalar_weyl {k M : ℕ} {θ δ : ℝ}
    (hk : 1 ≤ k) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hM : (4/δ)^(2^(4*k) : ℕ) ≤ (M:ℝ))
    (hs : δ*M ≤ ‖expSum (fun n => θ*(n:ℝ)^k) M‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ (4/δ)^(2^(4*k) : ℕ) ∧
      ∃ a : ℤ, |(q:ℝ)*θ-a| ≤ (4/δ)^(2^(4*k) : ℕ)/(M:ℝ)^k := by
  have hb : 4 ≤ 4/δ := by rw [le_div_iff₀ hd]; linarith
  apply inverse hk hb hM le_rfl (Leading.monomial θ k)
  rwa [show 4/(4/δ) = δ by field_simp]

#print axioms inverse
#print axioms scalar_weyl

end Scales.Upper.Weyl
