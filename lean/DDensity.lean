import DScale

/-! Final exponent accounting conditional on the spectral estimate. -/
noncomputable section
namespace Scales.Double.Density
open Scales.Upper Scales.Upper.Completion Scales.Upper.CountGap
open Scales.Upper.IntervalStep Scales.Double.Order Real Finset
open scoped BigOperators Classical

open UpperBudget (rounds rounds_size rounds_suffice log_r log_precision Forces)

def budget (C k r : ℕ) : ℝ := (k:ℝ)^C * log (2*r)^2

variable {k r n C : ℕ}

theorem D_one (C : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r) : 1 ≤ D C k r :=
  le_trans (by norm_num) (D_large C hk hr).1

lemma log_bins (hk : 3 ≤ k) (hr : 2 ≤ r) :
    log (bins k r) ≤ (k:ℝ)^5 * log (2*r) := by
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨he,_,_⟩ := PrimePartition.error_bounds k r hk (by exact_mod_cast hr)
  have hl := log_r hr
  rw [bins_eq hk hr, log_mul (by norm_num) (by positivity)]
  have hk5 : 27*(k:ℝ) ≤ (k:ℝ)^5 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hk' 4)) (by positivity)
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),log_precision hk hr,
    le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) k) hl,
    mul_le_mul_of_nonneg_right hk5 (zero_le_one.trans hl)]

lemma log_D (C : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r) :
    log (D C k r) ≤ (k:ℝ)^(C+C/2+14) * log (2*r) := by
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 2*(k:ℝ)+2 ≤ (k:ℝ)^2 := by nlinarith
  have h2 : (k:ℝ)+2 ≤ (k:ℝ)^2 := by nlinarith
  have h3 : 12*(k:ℝ)+4 ≤ (k:ℝ)^4 := by
    rw [pow_succ]
    have h : 27 ≤ (k:ℝ)^3 := (by norm_num : (27:ℝ) ≤ 3^3).trans
      (pow_le_pow_left₀ (by norm_num) hk' 3)
    nlinarith
  have h4 : ((k:ℝ)+2)^C ≤ (k:ℝ)^(C+C/2+1) := by
    have hh : ((k:ℝ)+2)^2 ≤ (k:ℝ)^3 := by
      nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-3 by linarith) (sq_nonneg (k:ℝ))]
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul, Nat.mul_comm C, pow_mul, ← pow_mul (k:ℝ) (C+C/2+1) 2]
    exact (pow_le_pow_left₀ (by positivity) hh C).trans (by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (by omega))
  have h5 := log_bins hk hr
  have hl : 0 ≤ log (bins k r) := log_natCast_nonneg _
  simp only [D,loss,cost,upperSize,alphaSize,log_pow,Nat.cast_pow,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ (k:ℝ)^2 * ((k:ℝ)^(C+C/2+1) * ((k:ℝ)^2 * ((k:ℝ)^4 * ((k:ℝ)^5 * log (2*r))))) := by
      gcongr
    _ = _ := by
      ring

lemma log_budget (C : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r) :
    log (D C k r ^ rounds k r * D C k r ^ 2) ≤ budget (C+C/2+28) k r := by
  have hd := D_one C hk hr
  have hl : 0 ≤ log (2*r) := zero_le_one.trans (log_r hr)
  have h : (524288:ℝ) ≤ (k:ℝ)^12 := (by norm_num : (524288:ℝ) ≤ 3^12).trans
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk) _)
  rw [← pow_add,log_pow]
  calc
    _ ≤ ((k:ℝ)^12 * (k:ℝ)^2 * log (2*r)) * ((k:ℝ)^(C+C/2+14) * log (2*r)) :=
      mul_le_mul ((rounds_size hk hr).trans (by gcongr)) (log_D C hk hr)
        (log_nonneg hd) (by positivity)
    _ = _ := by unfold budget; ring

#print axioms log_budget
/-- Non-rounded real threshold for the proof of the increment iteration. -/
def length (C k r : ℕ) : ℝ := D C k r ^ rounds k r * D C k r ^ 2

theorem length_one (C : ℕ) {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) :
    1 ≤ length C k r := by
  have h := D_one C hk hr
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h) (one_le_pow₀ h)

theorem density {C k r n : ℕ} (ht : Spectral C)
    (hk : 3 ≤ k) (hr : 2 ≤ r) (hn : budget (C+C/2+28) k r ≤ log (log n))
    (A : Finset ℕ) (hA : A ⊆ range n) (hd : 1/(r:ℝ) ≤ (A.card:ℝ)/n) :
    ∃ x d : ℕ, 0 < d ∧ ∀ j : Fin k, x+j.val*d ∈ A := by
  have hD := D_one C hk hr
  have h0 : 0 < D C k r := by linarith
  have ht0 : 0 < log n := by
    have hpos : 0 < budget (C+C/2+28) k r := by
      have : 0 < log (2*r) := zero_lt_one.trans_le (log_r hr)
      unfold budget
      positivity
    exact (log_pos_iff (log_natCast_nonneg n)).mp (hpos.trans_le hn) |>.trans' zero_lt_one
  have hreq : length C k r ≤ log n := (log_le_log_iff (zero_lt_one.trans_le (length_one C hk hr)) ht0).mp ((log_budget C hk hr).trans hn)
  exact Iteration.density k r n (rounds k r) ((D C k r)^2) (D C k r) hk hr (by positivity)
    hD (rounds_suffice hk hr) (step ht hk hr) hreq A hA hd

theorem forcing {C k r n : ℕ} (ht : Spectral C) (hk : 3 ≤ k) (hr : 2 ≤ r)
    (hn : length C k r ≤ log n) : Forces r k n := by
  intro χ
  let b : Fin r := ⟨0,by omega⟩
  let c (i : ℕ) : Fin r := if hi : i < n then χ ⟨i,hi⟩ else b
  have hD := D_one C hk hr
  have h0 : 0 < D C k r := by linarith
  obtain ⟨x,d,hd,h⟩ := Iteration.colouring k r n (rounds k r) ((D C k r)^2)
    (D C k r) hk hr (by positivity) hD (rounds_suffice hk hr) (step ht hk hr) hn c
  refine ⟨x,d,hd,(h ⟨k-1,by omega⟩).1,c x,?_⟩
  intro j hj hj'
  simpa only [c, dite_eq_left hj'] using (h ⟨j,hj⟩).2

/-- Include the ceiling at the final interval length. The extra unit in
the absolute constant takes care of this rounding. -/
theorem upper {C k r : ℕ} (ht : Spectral C) (hk : 3 ≤ k) (hr : 2 ≤ r) :
    ∃ N : ℕ, 1 < N ∧ Forces r k N ∧ log (log N) ≤ budget (C+C/2+29) k r := by
  let x := length C k r
  let N := ⌈exp x⌉₊
  have h1 : 1 ≤ x := length_one C hk hr
  have hx : 0 < x := by linarith
  have hn : exp x ≤ N := Nat.le_ceil _
  have hN : (1:ℝ) < N := (one_lt_exp_iff.mpr hx).trans_le hn
  have hl : x ≤ log N := (le_log_iff_exp_le (by linarith : (0:ℝ)<N)).mpr hn
  refine ⟨N, by exact_mod_cast hN, forcing ht hk hr hl, ?_⟩
  have hceil : (N:ℝ) < exp x + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  have he : log N ≤ 2*x := by
    calc
      _ ≤ log (2*exp x) := log_le_log (by linarith)
        (by linarith [one_lt_exp_iff.mpr hx])
      _ ≤ 2*x := by
        rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]
        linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hbase : 1 ≤ budget (C+C/2+28) k r :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))) (one_le_pow₀ (log_r hr))
  have hcost : log x ≤ budget (C+C/2+28) k r := log_budget C hk hr
  calc
    _ ≤ log (2*x) := log_le_log (by linarith) he
    _ ≤ 2 * budget (C+C/2+28) k r := by
      rw [log_mul (by norm_num) hx.ne']
      linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    _ ≤ (k:ℝ) * budget (C+C/2+28) k r :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ k by omega)) (by linarith)
    _ = _ := by unfold budget; rw [← mul_assoc,← pow_succ']

#print axioms density
#print axioms upper

end Scales.Double.Density
