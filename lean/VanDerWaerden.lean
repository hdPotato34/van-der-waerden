import DPaper
import LResults

/-!
# Two-sided bounds for van der Waerden numbers

Both arguments use the same least forcing length on the initial interval.
The first theorem expresses the equality of their underlying predicates.
The results below include a uniform lower bound for every palette, the
natural-logarithm binary constant and the comparison with exp(k^A).
-/

namespace VanDerWaerden

open Real
open Scales.Double (W)
open Scales.Convolution

theorem same_forcing (r k N : ℕ) :
    Scales.Upper.UpperBudget.Forces r k N ↔ Num.Forces r k N := Iff.rfl

/-- A characterization by the minimum over finite intervals.
Every index comes with its own membership witness. -/
theorem least_interval {r k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k) :
    IsLeast {N : ℕ | ∀ χ : Fin N → Fin r, ∃ a d : ℕ, 0 < d ∧
      ∃ z : Fin r, ∀ i : Fin k, ∃ h : a + i.val*d < N, χ ⟨a + i.val*d, h⟩ = z}
      (W r k) := by
  constructor
  · intro χ
    obtain ⟨a, d, hd, _, hz⟩ := Scales.Double.interval hk hr χ
    exact ⟨a, d, hd, hz⟩
  · intro N hN
    apply (Scales.Double.least hk hr).2 N
    intro χ
    obtain ⟨a, d, hd, z, hz⟩ := hN χ
    obtain ⟨hend, _⟩ := hz ⟨k-1, by omega⟩
    refine ⟨a, d, hd, hend, z, ?_⟩
    intro j hj _
    exact (hz ⟨j,hj⟩).choose_spec

/-- The extremal cardinality r_k(N) exists and satisfies both density bounds.
Here N and k are fixed before the inverse density is specified. -/
theorem largest_avoiding {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    ∃ m : ℕ, IsGreatest {n : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.range N ∧ S.card = n ∧
        ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a+i*d ∈ S} m ∧
      (∀ r : ℝ, 2 ≤ r → exp (exp ((k:ℝ)^128 * log (2*r)^2)) ≤ (N:ℝ) →
        (m:ℝ) < (N:ℝ) / r) ∧
      (1 < N → (k:ℝ)^128 * log 4 ^ 2 ≤ log (log N) →
        (m:ℝ) < 2 * (N:ℝ) * exp (-(sqrt (log (log (N:ℝ))) / (k:ℝ)^64))) := by
  classical
  let F := (Finset.range N).powerset.filter (fun S =>
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a+i*d ∈ S)
  have hF : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    rintro ⟨a, d, _, h⟩
    exact Finset.notMem_empty _ (h 0 (by omega))
  obtain ⟨S, hs, hmax⟩ := Finset.exists_max_image F Finset.card hF
  obtain ⟨hs₀, ha⟩ := Finset.mem_filter.mp hs
  have hS := Finset.mem_powerset.mp hs₀
  refine ⟨S.card, ⟨⟨S, hS, rfl, ha⟩, ?_⟩, ?_, ?_⟩
  · rintro n ⟨T, ht, rfl, ht'⟩
    exact hmax T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht, ht'⟩)
  · intro r hr hn
    rw [lt_div_iff₀ (by linarith : 0 < r), mul_comm]
    exact lt_of_not_ge (fun h => ha (Scales.Double.density_real hk hr hn S hS h))
  · intro hN hsize
    exact Scales.Double.avoiding_card hk hN hsize S hS ha

/-- The threshold in k does not depend on the number of colours. -/
theorem bounds (ε : ℝ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k r : ℕ, k₀ ≤ k → 2 ≤ r →
      let L := log ((k : ℝ) * log r) / log 2
      let s := min (sqrt (2*L/3)) (log k / log 2)
      (1-ε) * s * (L - s^2/2) < log (log (W r k : ℝ)) / log 2 ∧
        log (log (W r k : ℝ)) ≤ (k : ℝ)^128 * log (2*r)^2 := by
  obtain ⟨k₀, hlo⟩ := Num.lower_bound ε hε
  refine ⟨max k₀ 3, fun k r hk hr => ?_⟩
  have hk' : 3 ≤ k := (le_max_right _ _).trans hk
  have hf := (Scales.Double.least hk' hr).1
  exact ⟨hlo k r _ ((le_max_left _ _).trans hk) hr ((same_forcing _ _ _).mp hf),
    Scales.Double.van_der_waerden hk' hr⟩

/-- The same prime gives the growth estimate and the avoiding cyclic colouring. -/
theorem prime_sandwich (ε : ℝ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k r : ℕ, k₀ ≤ k → 2 ≤ r →
      ∃ p : ℕ, Nat.Prime p ∧ k < p ∧ p < W r k ∧
        (let L := log ((k : ℝ) * log r) / log 2
         let s := min (sqrt (2*L/3)) (log k / log 2)
         (1-ε) * s * (L - s^2/2) ≤ log (log (p : ℝ)) / log 2) ∧
        ∃ χ : ℕ → Fin r, (∀ a, χ (a%p) = χ a) ∧
          ∀ a d : ℕ, 0 < d → d < p → ∀ z : Fin r, ∃ i : Fin k, χ (a+i.val*d) ≠ z := by
  obtain ⟨n, h⟩ := Num.all_colours ε hε
  refine ⟨max n 3, fun k r hk hr => ?_⟩
  have hk' : 3 ≤ k := (le_max_right _ _).trans hk
  obtain ⟨p, hp, hkp, he, χ, hχ, ha⟩ := h k r ((le_max_left _ _).trans hk) hr
  have hf := (same_forcing _ _ _).mp (Scales.Double.least hk' hr).1
  exact ⟨p, hp, hkp, Num.after_cycle (χ := χ) hf ha, he, χ, hχ⟩

/-- Restrict a signing of a prime cycle to the initial interval. -/
private theorem cycle_lt {r k p : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k)
    (f : ℕ → Bool)
    (hs : ∀ a d : ℕ, 0 < d → d < p →
      |∑ j : Fin k, if f (a + j.val*d) then (1 : ℝ) else -1| < 1 * k) :
    p < W r k := by
  let χ : ℕ → Fin r := fun n => ⟨if f n then 1 else 0, by split <;> omega⟩
  apply Num.after_cycle (χ := χ) ((same_forcing _ _ _).mp (Scales.Double.least hk hr).1)
  intro a d hd he b
  by_contra! hn
  have hdp : d < p := by
    have := Nat.le_mul_of_pos_left d (by omega : 0 < k - 1)
    omega
  have hb : ∀ j : Fin k, (if f (a+j.val*d) then 1 else 0 : ℕ) = b.val := by
    intro j
    have hj := (Nat.add_le_add_left (Nat.mul_le_mul_right d
      (show j.val ≤ k-1 by omega)) a).trans_lt he
    exact congrArg Fin.val (hn j.val j.isLt hj)
  have hc : ∀ j : Fin k, (if f (a+j.val*d) then (1 : ℝ) else -1) =
      (if b.val = 1 then (1 : ℝ) else -1) := by
    intro j
    rw [← hb j]
    cases f (a+j.val*d) <;> norm_num
  have h := hs a d hd hdp
  simp_rw [hc] at h
  split_ifs at h <;> simp at h

/-- The binary lower estimate holds for every palette of at least two colours. -/
theorem two_sided {c : ℝ} (hc : c < sqrt (8/(27*log 2))) :
    ∃ k₀ : ℕ, ∀ k r : ℕ, k₀ ≤ k → 2 ≤ r →
      c * sqrt ((log k)^3) < log (log (W r k : ℝ)) ∧
        log (log (W r k : ℝ)) ≤ (k : ℝ)^128 * log (2*r)^2 := by
  obtain ⟨k₀, h⟩ := discrepancy_primes hc (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max k₀ 3, fun k r hk hr => ?_⟩
  have hk' : 3 ≤ k := (le_max_right _ _).trans hk
  obtain ⟨p, hp, _, hl, f, _, hs⟩ := h k ((le_max_left _ _).trans hk)
  have h₁ : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have h₂ : (p : ℝ) < W r k := by exact_mod_cast cycle_lt hr hk' f hs
  exact ⟨hl.trans_lt (log_lt_log (log_pos h₁) (log_lt_log (by linarith) h₂)),
    Scales.Double.van_der_waerden hk' hr⟩

/-- No upper bound exp(k^A) with fixed real A can hold eventually. -/
theorem superexponential (A : ℝ) :
    ∃ k₀ : ℕ, ∀ k r : ℕ, k₀ ≤ k → 2 ≤ r → exp ((k : ℝ)^A) < W r k := by
  let c := sqrt (8/(27*log 2))/2
  have hp : 0 < sqrt (8/(27*log 2)) := by
    have h₂ : 0 < log 2 := log_pos (by norm_num)
    positivity
  have hc : 0 < c := half_pos hp
  obtain ⟨n, h⟩ := two_sided (c := c) (half_lt_self hp)
  obtain ⟨m, hm⟩ := exists_nat_gt (exp ((A/c)^2))
  refine ⟨max (max n m) 3, fun k r hk hr => ?_⟩
  obtain ⟨hk₀, hk₃⟩ := max_le_iff.mp hk
  obtain ⟨hn, hm'⟩ := max_le_iff.mp hk₀
  have hkpos : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hlog := log_pos hkpos
  have ha : (A/c)^2 < log k :=
    (lt_log_iff_exp_lt (by linarith : (0 : ℝ) < k)).mpr
      (hm.trans_le (by exact_mod_cast hm'))
  have hb : A < c * sqrt (log k) := by
    rw [mul_comm, ← div_lt_iff₀ hc]
    nlinarith [sq_sqrt hlog.le, sqrt_nonneg (log (k : ℝ))]
  have hu : log k * A < log (log (W r k : ℝ)) := by
    apply lt_trans (mul_lt_mul_of_pos_left hb hlog) _
    rw [show log k * (c * sqrt (log k)) = c * sqrt ((log k)^3) by
      rw [show (log k)^3 = (log k)^2 * log k by ring,
        sqrt_mul (sq_nonneg _), sqrt_sq hlog.le]; ring]
    exact (h k r hn hr).1
  obtain ⟨a, d, hd, hend, _⟩ := Scales.Double.interval hk₃ hr
    (fun _ => ⟨0, by omega⟩)
  have hw : 1 < (W r k : ℝ) := by
    have := Nat.le_mul_of_pos_right (k-1) hd
    exact_mod_cast (show 1 < W r k by omega)
  rw [rpow_def_of_pos (by linarith : 0 < (k : ℝ))]
  exact (lt_log_iff_exp_lt (by linarith : 0 < (W r k : ℝ))).mp
    ((lt_log_iff_exp_lt (log_pos hw)).mp hu)

#print axioms same_forcing
#print axioms least_interval
#print axioms largest_avoiding
#print axioms bounds
#print axioms prime_sandwich
#print axioms two_sided
#print axioms superexponential

end VanDerWaerden
