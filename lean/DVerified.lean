import DDensity
import DSpectral

/-! The unconditional double exponential upper bound.
W counts an interval by its number of terms, starting at zero. -/
noncomputable section
namespace Scales.Double
open Real Finset Scales.Upper.UpperBudget
open scoped Classical

theorem upper {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) :
    ∃ N : ℕ, 1 < N ∧ Forces r k N ∧
      log (log N) ≤ (k:ℝ)^128 * log (2*r)^2 :=
  by
    have h := Density.upper spectral hk hr
    unfold Density.budget at h
    rw [show 66+66/2+29=(128:ℕ) by decide] at h
    exact h

theorem density {k r n : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r)
    (hn : (k:ℝ)^127 * log (2*r)^2 ≤ log (log n))
    (S : Finset ℕ) (hS : S ⊆ range n) (hd : 1/(r:ℝ) ≤ (S.card:ℝ)/n) :
    ∃ x d : ℕ, 0 < d ∧ ∀ j : Fin k, x+j.val*d ∈ S :=
  Density.density spectral hk hr hn S hS hd

/-- The least interval length forcing a monochromatic progression.
The fallback value is unreachable for k ≥ 3 and r ≥ 2. -/
def W (r k : ℕ) : ℕ :=
  if h : ∃ n, Forces r k n then Nat.find h else 0

theorem least {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) :
    Forces r k (W r k) ∧ ∀ n, Forces r k n → W r k ≤ n := by
  obtain ⟨n,_,hn,_⟩ := upper hk hr
  have h : ∃ n, Forces r k n := ⟨n,hn⟩
  rw [W, dite_eq_left h]
  exact ⟨Nat.find_spec h,fun _ h' => Nat.find_min' h h'⟩

theorem interval {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) :
    ∀ χ : Fin (W r k) → Fin r, ∃ a d : ℕ, 0 < d ∧ a+(k-1)*d < W r k ∧
      ∃ b : Fin r, ∀ j : Fin k, ∃ hj : a+j.val*d < W r k, χ ⟨a+j.val*d,hj⟩ = b := by
  intro χ
  obtain ⟨a,d,hd,he,b,hb⟩ := (least hk hr).1 χ
  refine ⟨a,d,hd,he,b,fun j => ?_⟩
  have hj := lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d
    (by omega : j.val ≤ k-1)) a) he
  exact ⟨hj,hb _ j.isLt hj⟩

theorem van_der_waerden {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) :
    log (log (W r k)) ≤ (k:ℝ)^128 * log (2*r)^2 := by
  obtain ⟨N,_,hN,hl⟩ := upper hk hr
  obtain ⟨hW,hmin⟩ := least hk hr
  obtain ⟨a,d,hd,ha,_⟩ := hW (fun _ => ⟨0,by omega⟩)
  have h1 : (1:ℝ) < W r k := by
    have ht := Nat.le_mul_of_pos_right (k-1) hd
    exact_mod_cast (by omega : 1 < W r k)
  have h2 : (W r k : ℝ) ≤ N := by exact_mod_cast hmin N hN
  exact (log_le_log (log_pos h1) (log_le_log (by linarith) h2)).trans hl


theorem double_exponential :
    ∃ c : ℕ, ∀ k r : ℕ, 3 ≤ k → 2 ≤ r →
      log (log (W r k)) ≤ (k:ℝ)^c * log (2*r)^2 :=
  ⟨128,fun _ _ hk hr => van_der_waerden hk hr⟩

theorem forcing_length {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) :
    (W r k:ℝ) ≤ exp (exp ((k:ℝ)^128 * log (2*r)^2)) := by
  obtain ⟨hW,_⟩ := least hk hr
  obtain ⟨a,d,hd,ha,_⟩ := hW (fun _ => ⟨0,by omega⟩)
  have h1 : (1:ℝ) < W r k := by
    have ht := Nat.le_mul_of_pos_right (k-1) hd
    exact_mod_cast (by omega : 1 < W r k)
  exact (log_le_iff_le_exp (by linarith : (0:ℝ) < W r k)).mp
    ((log_le_iff_le_exp (log_pos h1)).mp (van_der_waerden hk hr))

#print axioms upper
#print axioms density
#print axioms least
#print axioms interval
#print axioms van_der_waerden
#print axioms double_exponential
#print axioms forcing_length
end Scales.Double
