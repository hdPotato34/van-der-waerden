import IntervalStep
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr

/-! Converting the single-test case of Theorem 10 to the precise increment of Section 7.
All lengths refer to the natural representatives of prime-field elements. -/
namespace Scales.Upper.PrimePartition
open Finset Real IntervalStep Completion
open scoped BigOperators
noncomputable section

def Approx {p : ℕ} [Fact p.Prime] (H ε : ℝ) (V : ZMod p → ℝ) : Prop :=
  ∃ (m : ℕ) (f : ZMod p → Fin m) (v : Fin m → ℝ),
    (∀ a, Ordinary (restrictCell p (cell f a))) ∧
    (m : ℝ) * exp (log p / H) ≤ p ∧ (𝔼 t, |V t - v (f t)|) ≤ ε

def exponent (C k : ℕ) : ℕ := 2^(C*k)

def cost (C k : ℕ) (ε : ℝ) : ℝ := (2 / ε)^exponent C k

/-- The precise statement needed from Theorem 10 for the upper bound.
Only one real test of bound one is used at a time. -/
def SingleTest (C : ℕ) : Prop :=
  ∀ (s p : ℕ) [Fact p.Prime] (ε : ℝ), 2 ≤ s → 0 < ε → ε ≤ 1 →
    cost C (s+1) ε ≤ log p →
    ∀ V : ZMod p → ℝ, unitBound V →
      (∀ f : ZMod p → ℂ, ‖𝔼 t, f t * (V t : ℂ)‖ ≤ Progression.gowers s f) →
        Approx (cost C (s+1) ε) ε V

theorem ordinary_prefix {S : Finset ℕ} (n : ℕ) (ho : Ordinary S) :
    Ordinary (S.filter (· < n)) := by
  obtain ⟨x,d,m,hd,rfl⟩ := ho
  induction m with
  | zero => exact ⟨x,d,0,hd, by simp⟩
  | succ m ih =>
    by_cases ha : x + m*d < n
    · refine ⟨x,d,m+1,hd,filter_true_of_mem (fun i hi => ?_)⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact lt_of_le_of_lt (Nat.add_le_add_left
        (Nat.mul_le_mul_right d (Nat.le_of_lt_succ (mem_range.mp hj))) x) ha
    · rw [range_add_one, image_insert, filter_insert, ite_eq_right ha]
      exact ih

theorem restrict {n p : ℕ} (hn : n ≤ p) {S : Finset (ZMod p)}
    (ho : Ordinary (restrictCell p S)) : Ordinary (restrictCell n S) := by
  convert ordinary_prefix n ho using 1
  ext t
  simp only [restrictCell, mem_filter, mem_range]
  exact ⟨fun h => ⟨⟨h.1.trans_le hn, h.2⟩, h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩

theorem cost_ge (C k : ℕ) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    2 / ε ≤ cost C k ε := by
  have hh : 1 ≤ 2/ε := (le_div_iff₀ he).mpr (by linarith)
  exact (pow_one (2/ε)).symm.le.trans
    (pow_le_pow_right₀ hh (show 1 ≤ exponent C k from Nat.one_le_iff_ne_zero.mpr (by unfold exponent; positivity)))

theorem cost_one (C k : ℕ) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    1 ≤ cost C k ε :=
  le_trans ((le_div_iff₀ he).mpr (by linarith)) (cost_ge C k he he')

theorem partitions_of_single {s n p C : ℕ} [Fact p.Prime]
    (ht : SingleTest C) (hs : 2 ≤ s) (hn : 0 < n) (hp : n ≤ p)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hsize : (2 * cost C (s+1) ε)^2 ≤ log n) :
    TestPartitions p n s (exp (log n / (2 * cost C (s+1) ε))) ε := by
  let H := cost C (s+1) ε
  have hH : 1 ≤ H := cost_one _ _ he he'
  have hH0 : 0 < H := by linarith
  have hn' : 0 < (n : ℝ) := by positivity
  have hP : 0 < (p : ℝ) := by exact_mod_cast (hn.trans_le hp)
  have hlog := log_le_log hn' (show (n:ℝ) ≤ p by exact_mod_cast hp)
  change (2 * H)^2 ≤ log n at hsize
  have hthreshold : H ≤ log p := by nlinarith
  have hprec : log (1/ε) ≤ log n / (2*H) := by
    have h1 : 1 / ε ≤ H :=
      le_trans (div_le_div_of_nonneg_right (by norm_num) he.le) (cost_ge C _ he he')
    have h2 : log (1/ε) ≤ H := (log_le_self (by positivity)).trans h1
    apply h2.trans
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hwidth : exp (log n / (2*H)) ≤ ε * exp (log p / H) := by
    rw [← exp_log he, ← exp_add, exp_le_exp]
    rw [one_div, log_inv] at hprec
    have h3 := div_le_div_of_nonneg_right hlog hH0.le
    have h4 : log n / H = 2 * (log n / (2*H)) := by field_simp
    linarith
  intro V hv htest
  obtain ⟨m,f,v,hpart,hm,herr⟩ := ht s p ε hs he he' hthreshold V hv htest
  refine ⟨m,f,v,fun a => restrict hp (hpart a), ?_,herr⟩
  apply (div_le_iff₀ hP).mpr
  calc
    _ ≤ (m:ℝ) * (ε * exp (log p / H)) :=
      mul_le_mul_of_nonneg_left hwidth (Nat.cast_nonneg _)
    _ = ε * ((m:ℝ) * exp (log p / H)) := by ring
    _ ≤ ε * p := mul_le_mul_of_nonneg_left hm he.le

theorem prime_between {t : ℕ} (ht : 0 < t) :
    ∃ p : ℕ, p.Prime ∧ 2*t < p ∧ p < 4*t := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2*t) (by omega)
  refine ⟨p,hp,hlo,?_⟩
  have hne : p ≠ 4*t := by
    intro he
    have hdiv : 2 ∣ p := by rw [he]; exact ⟨2*t, by ring⟩
    rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega
  omega

theorem error_bounds (k : ℕ) (r : ℝ) (hk : 3 ≤ k) (hr : 2 ≤ r) :
    0 < error k r ∧ error k r ≤ 1 ∧ 16 * k * r^k ≤ 2 / error k r := by
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk0 : 0 < (k : ℝ) := by linarith
  have hr0 : 0 < r := by linarith
  have hpow : 1 ≤ r ^ k := one_le_pow₀ (by linarith)
  have h3 := one_le_pow₀ hk1 (n:=3)
  have hke : (k:ℝ) ≤ (k:ℝ)^3 := by
    simpa using (pow_le_pow_right₀ hk1 (show 1 ≤ (3:ℕ) by decide))
  have he : 0 < error k r := by unfold error; positivity
  have h2 : (2 : ℝ) / error k r = 65536 * k^3 * r^k := by
    simp only [error, one_div, inv_pow]
    field_simp
    ring
  refine ⟨he,?_,?_⟩
  · unfold error
    rw [div_le_iff₀ (by positivity), one_mul]
    have hp : (1/r)^k ≤ 1 := pow_le_one₀ (by positivity)
      ((div_le_iff₀ hr0).mpr (by linarith))
    linarith
  · rw [h2]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem step {C k r : ℕ} (ht : SingleTest C) (hk : 3 ≤ k) (hr : 2 ≤ r) (n : ℕ)
    (hn : (2 * cost C k (error k r))^2 ≤ log n)
    (A : Finset ℕ) (hA : A ⊆ range n)
    (hf : ∀ x d : ℕ, 0 < d → (∀ j : Fin k, x+j.val*d ∈ A) → False)
    (hd : 1/(r:ℝ) ≤ (A.card:ℝ)/n) :
    ∃ S : Finset ℕ, S ⊆ range n ∧ Ordinary S ∧
      exp (log n / (2 * cost C k (error k r))) ≤ (S.card:ℝ) ∧
      gain k * ((A.card:ℝ)/n)*S.card < ((S ∩ A).card:ℝ) := by
  have hr' : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  obtain ⟨he, he', hm⟩ := error_bounds k r hk hr'
  have h1 := cost_one C k he he'
  have h2 : cost C k (error k r) ≤ log n := by nlinarith
  have hs : 16 * k * (r:ℝ)^k ≤ (n:ℝ) :=
    (hm.trans (cost_ge C k he he')).trans (h2.trans (log_le_self (by positivity)))
  have hn' : 0 < n := by
    by_contra! hx
    have hz : n = 0 := by omega
    rw [hz, Nat.cast_zero, log_zero] at h2
    linarith
  obtain ⟨p,hp,hlo,hhi⟩ := prime_between hn'
  let : Fact p.Prime := ⟨hp⟩
  apply interval_increment hk hlo hhi hA hf hr' (exp_pos _).le hd hs
  have h := partitions_of_single (p:=p) (s:=k-1) ht (by omega) hn' (by omega) he he'
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at h
  exact h hn

#print axioms restrict
#print axioms partitions_of_single
#print axioms step
end
end Scales.Upper.PrimePartition
