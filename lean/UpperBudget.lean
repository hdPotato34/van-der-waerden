import PrimePartition
import Iteration
import Mathlib.Algebra.Order.Floor.Semiring

/-! Quantitative passage from a single-test approximation to ordinary
van der Waerden numbers. The only external mathematical premise is
PrimePartition.SingleTest. The ceiling loss is included. -/

noncomputable section
namespace Scales.Upper.UpperBudget
open Real Finset IntervalStep PrimePartition

def rounds (k r : ℕ) : ℕ := ⌈262144 * (k:ℝ)^2 * log (2*r)⌉₊

def D (C k r : ℕ) : ℝ := 2 * cost C k (error k r)

def budget (C k r : ℕ) : ℝ := (2:ℝ)^(C*k) * log (2*r)^2

theorem log_r {r : ℕ} (hr : 2 ≤ r) : 1 ≤ log (2*r) := by
  have h : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hh := log_le_log (show (0:ℝ) < 2 by norm_num)
    (show (2:ℝ) ≤ r by exact_mod_cast hr)
  rw [log_mul (by norm_num) (by positivity)]
  linarith

theorem rounds_suffice {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) :
    (r:ℝ) < gain k ^ rounds k r := by
  let u : ℝ := 1/(65536*(k:ℝ)^2)
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hr0 : 0 < (r:ℝ) := by positivity
  have hu : 0 < u := by unfold u; positivity
  have hu1 : u ≤ 1 := by
    unfold u
    rw [div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ hk' (n:=2)]
  have hg : 0 < gain k := zero_lt_one.trans_le (gain_bounds (k:=k) (by omega)).1
  have hz : u/2 ≤ log (gain k) := by
    apply le_trans _ (le_log_one_add_of_nonneg hu.le)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  apply (log_lt_log_iff hr0 (pow_pos hg _)).mp
  rw [log_pow]
  calc
    _ < log (2*r) := log_lt_log hr0 (by linarith)
    _ ≤ 2 * log (2*r) := by linarith [log_r hr]
    _ = (262144 * (k:ℝ)^2 * log (2*r)) * (u/2) := by
      unfold u
      field_simp
      ring
    _ ≤ (rounds k r : ℝ) * log (gain k) :=
      mul_le_mul (Nat.le_ceil _) hz (by positivity) (by positivity)

theorem rounds_size {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) :
    ((rounds k r + 2 : ℕ):ℝ) ≤ 524288 * (k:ℝ)^2 * log (2*r) := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hl := log_r hr
  have hw := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk' (n:=2)) hl
  have ha : (rounds k r : ℝ) < 262144 * (k:ℝ)^2 * log (2*r) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  push_cast
  linarith

theorem log_precision {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) :
    log (2 / error k r) ≤ 20 * k * log (2*r) := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hl := log_r hr
  have he : 2 / error k r = 2^16 * (k:ℝ)^3 * (r:ℝ)^k := by
    simp only [error, one_div, inv_pow]
    field_simp
    ring
  rw [he, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow]
  push_cast
  have hrl := log_le_log (by positivity : 0 < (r:ℝ)) (show (r:ℝ) ≤ 2*r by linarith)
  have hkl := log_le_self (show (0:ℝ) ≤ k by positivity)
  have ht : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith [mul_le_mul_of_nonneg_left hrl (Nat.cast_nonneg (α:=ℝ) k),
    le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) k) hl]

theorem D_one (C : ℕ) {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) : 1 ≤ D C k r := by
  obtain ⟨he,he',_⟩ := error_bounds k r hk (by exact_mod_cast hr)
  unfold D
  linarith [cost_one C k he he']

theorem log_D (C : ℕ) {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) :
    log (D C k r) ≤ 32 * (2:ℝ)^(C*k) * k * log (2*r) := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hl := log_r hr
  have ht : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hw := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=C*k)) hk') hl
  obtain ⟨he,he',_⟩ := error_bounds k r hk (by exact_mod_cast hr)
  have hc := cost_one C k he he'
  rw [D, log_mul (by norm_num) (by linarith : cost C k (error k r) ≠ 0), cost, log_pow,
    exponent]
  push_cast
  linarith [mul_le_mul_of_nonneg_left (log_precision hk hr)
    (show 0 ≤ (2:ℝ)^(C*k) by positivity)]

theorem log_budget (C : ℕ) {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) :
    log (D C k r ^ rounds k r * D C k r ^ 2) ≤ budget (C+11) k r := by
  have hd := D_one C hk hr
  have hl : 0 ≤ log (2*r) := zero_le_one.trans (log_r hr)
  have hpow : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
  have h24 : (2:ℝ)^24 ≤ 2^(8*k) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [← pow_add, log_pow]
  calc
    _ ≤ (524288 * (k:ℝ)^2 * log (2*r)) * (32 * (2:ℝ)^(C*k) * k * log (2*r)) :=
      mul_le_mul (rounds_size hk hr) (log_D C hk hr) (log_nonneg hd) (by positivity)
    _ = 2^24 * (k:ℝ)^3 * 2^(C*k) * log (2*r)^2 := by ring
    _ ≤ 2^(8*k) * ((2:ℝ)^k)^3 * 2^(C*k) * log (2*r)^2 := by gcongr
    _ = budget (C+11) k r := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      unfold budget
      rw [show 8*k+k*3+C*k=(C+11)*k by ring]

/-- Non-rounded real threshold for the proof of the increment iteration. -/
def length (C k r : ℕ) : ℝ := D C k r ^ rounds k r * D C k r ^ 2

theorem length_one (C : ℕ) {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) :
    1 ≤ length C k r := by
  have h := D_one C hk hr
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h) (one_le_pow₀ h)

theorem density {C k r n : ℕ} (ht : SingleTest C)
    (hk : 3 ≤ k) (hr : 2 ≤ r) (hn : budget (C+11) k r ≤ log (log n))
    (A : Finset ℕ) (hA : A ⊆ range n) (hd : 1/(r:ℝ) ≤ (A.card:ℝ)/n) :
    ∃ x d : ℕ, 0 < d ∧ ∀ j : Fin k, x+j.val*d ∈ A := by
  have hD := D_one C hk hr
  have h0 : 0 < D C k r := by linarith
  have ht0 : 0 < log n := by
    have hpos : 0 < budget (C+11) k r := by
      have : 0 < log (2*r) := zero_lt_one.trans_le (log_r hr)
      unfold budget
      positivity
    exact (log_pos_iff (log_natCast_nonneg n)).mp (hpos.trans_le hn) |>.trans' zero_lt_one
  have hreq : length C k r ≤ log n := (log_le_log_iff (zero_lt_one.trans_le (length_one C hk hr)) ht0).mp ((log_budget C hk hr).trans hn)
  exact Iteration.density k r n (rounds k r) ((D C k r)^2) (D C k r) hk hr (by positivity)
    hD (rounds_suffice hk hr) (step ht hk hr) hreq A hA hd

/-- The concrete finite forcing predicate also used in Scales.van_der_waerden. -/
def Forces (r k N : ℕ) : Prop :=
  ∀ χ : Fin N → Fin r, ∃ a d : ℕ, 0 < d ∧ a+(k-1)*d < N ∧
    ∃ b : Fin r, ∀ j < k, ∀ hj : a+j*d < N, χ ⟨a+j*d,hj⟩ = b

theorem forcing {C k r n : ℕ} (ht : SingleTest C) (hk : 3 ≤ k) (hr : 2 ≤ r)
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
theorem upper {C k r : ℕ} (ht : SingleTest C) (hk : 3 ≤ k) (hr : 2 ≤ r) :
    ∃ N : ℕ, 1 < N ∧ Forces r k N ∧ log (log N) ≤ budget (C+12) k r := by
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
  have hbase : 1 ≤ budget (C+11) k r :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (log_r hr))
  have hcost : log x ≤ budget (C+11) k r := log_budget C hk hr
  calc
    _ ≤ log (2*x) := log_le_log (by linarith) he
    _ ≤ 2 * budget (C+11) k r := by
      rw [log_mul (by norm_num) hx.ne']
      linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    _ ≤ 2^k * budget (C+11) k r :=
      mul_le_mul_of_nonneg_right (by simpa using (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ k by omega))) (by linarith)
    _ = _ := by
      unfold budget
      rw [← mul_assoc, ← pow_add, show k + (C+11)*k=(C+12)*k by ring]

#print axioms rounds_suffice
#print axioms log_budget
#print axioms density
#print axioms upper
end Scales.Upper.UpperBudget
