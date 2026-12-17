import DVerified

/-! The inverse density may be a real number. Rounding it up consumes
the spare factor k in the explicit upper bound. We also record the
inverted bound for sets avoiding nonconstant progressions. -/

namespace Scales.Double
open Real Finset

theorem density_real {k N : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 2 ≤ r)
    (hN : exp (exp ((k:ℝ)^128 * log (2*r)^2)) ≤ (N:ℝ))
    (S : Finset ℕ) (hS : S ⊆ range N) (hd : (N:ℝ) ≤ r * S.card) :
    ∃ a d : ℕ, 0 < d ∧ ∀ j : ℕ, j < k → a+j*d ∈ S := by
  let m := ⌈r⌉₊
  have hm : r ≤ (m:ℝ) := Nat.le_ceil r
  have hm2 : 2 ≤ m := by exact_mod_cast (show (2:ℝ) ≤ m from hr.trans hm)
  have hr0 : 0 < r := by linarith
  have hN0 : (0:ℝ) < N := (exp_pos _).trans_le hN
  have hN1 := log_le_log (exp_pos _) hN
  rw [log_exp] at hN1
  have hN2 := log_le_log (exp_pos _) hN1
  rw [log_exp] at hN2
  have hlog : 2 * log (2 * (m:ℝ)) ≤ 3 * log (2*r) := by
    have ht : (m:ℝ) < r+1 := Nat.ceil_lt_add_one hr0.le
    have hbase : (2 * (m:ℝ))^2 ≤ (2*r)^3 := by
      have hu : 2*(m:ℝ) ≤ 3*r := by linarith
      have h1 : (2*(m:ℝ))^2 ≤ (3*r)^2 := pow_le_pow_left₀ (by positivity) hu _
      have h2 := mul_le_mul_of_nonneg_right hr (sq_nonneg r)
      linarith only [h1,h2,sq_nonneg r]
    have hlog := log_le_log (by have : (0:ℝ) < m := hr0.trans_le hm;positivity :
      (0:ℝ) < (2*m)^2) hbase
    rw [log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at hlog
    exact hlog
  have hs : log (2*(m:ℝ))^2 ≤ k * log (2*r)^2 := by
    have hn := log_nonneg (show (1:ℝ) ≤ 2*m by linarith)
    have hh := pow_le_pow_left₀ (by positivity) hlog 2
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    have hb := mul_le_mul_of_nonneg_right hk' (sq_nonneg (log (2*r)))
    linarith [sq_nonneg (log (2*r))]
  have hbudget : (k:ℝ)^127 * log (2*m)^2 ≤ log (log N) := by
    apply le_trans _ hN2
    apply le_trans (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [← mul_assoc,← pow_succ]
  have hratio : 1/(m:ℝ) ≤ (S.card:ℝ)/N := by
    rw [div_le_div_iff₀ (by linarith : (0:ℝ) < m) hN0, one_mul, mul_comm]
    exact hd.trans (mul_le_mul_of_nonneg_right hm (by positivity))
  obtain ⟨a,d,hp,hh⟩ := density hk hm2 hbudget S hS hratio
  exact ⟨a,d,hp,fun j hj => hh ⟨j,hj⟩⟩

theorem avoiding_card {k N : ℕ} (hk : 3 ≤ k) (hN : 1 < N)
    (hsize : (k:ℝ)^128 * log 4 ^ 2 ≤ log (log N))
    (S : Finset ℕ) (hS : S ⊆ range N)
    (havoids : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ j : ℕ, j < k → a+j*d ∈ S) :
    (S.card:ℝ) < 2 * (N:ℝ) * exp (-(√(log (log (N:ℝ))) / (k:ℝ)^64)) := by
  let y : ℝ := √(log (log (N:ℝ))) / (k:ℝ)^64
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ log (log (N:ℝ)) := le_trans (by positivity) hsize
  have he : ((k:ℝ)^64)^2 = (k:ℝ)^128 := by
    rw [← pow_mul]
  have hy : log 4 ≤ y := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < (k:ℝ)^64)).mpr
    apply (Real.le_sqrt (mul_nonneg (log_nonneg (by norm_num)) (by positivity)) hlog).mpr
    rw [mul_pow, he, mul_comm]
    exact hsize
  have hy2 : (k:ℝ)^128 * y^2 = log (log N) := by
    dsimp [y]
    rw [div_pow, sq_sqrt hlog, he]
    field_simp
  have hr : 2 ≤ exp y / 2 := by
    have h4 := exp_le_exp.mpr hy
    rw [exp_log (by norm_num)] at h4
    linarith
  have ht : exp (exp ((k:ℝ)^128 * log (2*(exp y/2))^2)) ≤ (N:ℝ) := by
    rw [show 2*(exp y/2) = exp y by ring, log_exp, hy2,
      exp_log (log_pos hn), exp_log (by linarith : (0:ℝ) < N)]
  change (S.card:ℝ) < 2 * (N:ℝ) * exp (-y)
  rw [exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos _)]
  by_contra! h
  apply havoids
  apply density_real hk hr ht S hS
  linarith

#print axioms density_real
#print axioms avoiding_card
end Scales.Double
