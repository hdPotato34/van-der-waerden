import LColours
import LInfinite
import LECohen

/-! Main results stated without project-specific definitions.
The logarithm is natural. A Boolean true encodes the sign +1. -/
namespace Scales.Convolution
open Real Finset

theorem colours (ε : ℝ) (he : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k r : ℕ, k₀ ≤ k → 2 ≤ r →
      ∃ p : ℕ, Nat.Prime p ∧ k < p ∧
        (let L := log ((k:ℝ) * log r) / log 2
         let s := min (sqrt (2*L/3)) (log k/log 2)
         (1-ε)*s*(L-s^2/2) ≤ log (log p)/log 2) ∧
        ∃ χ : ℕ → Fin r, (∀ a, χ (a%p) = χ a) ∧
        ∀ a d : ℕ, 0 < d → d < p → ∀ z : Fin r, ∃ i : Fin k, χ (a+i.val*d) ≠ z := by
  obtain ⟨k₀,h⟩ := Num.all_colours ε he
  refine ⟨k₀,fun k r hk hr => ?_⟩
  obtain ⟨p,hp,hkp,hl,χ,ha,_⟩ := h k r hk hr
  exact ⟨p,hp,hkp,hl,χ,ha⟩

theorem discrepancy_primes {c ε : ℝ}
    (hc : c < sqrt (8/(27*log 2))) (he : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ p : ℕ, Nat.Prime p ∧ k < p ∧
        c * sqrt ((log k)^3) ≤ log (log (p:ℝ)) ∧
        ∃ f : ℕ → Bool, (∀ a, f (a%p) = f a) ∧
        ∀ a d : ℕ, 0 < d → d < p →
        |∑ j : Fin k, if f (a+j.val*d) then (1:ℝ) else -1| < ε * k :=
  Num.balanced_primes hc he

theorem integers :
    ∃ f : ℤ → Bool,
      (∀ c : ℝ, c < sqrt (8/(27*log 2)) → ∀ ε : ℝ, 0 < ε →
        ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ (a : ℤ) (d : ℕ), 1 ≤ d →
        (d:ℝ) ≤ exp (exp (c*sqrt ((log k)^3))) →
        |∑ i : Fin k, if f (a + (i.val:ℤ)*(d:ℤ)) then (1:ℝ) else -1| ≤ ε*k) ∧
      (∀ (C : ℝ), (27*log 2/8)^(1/3:ℝ) < C → ∀ ε : ℝ, 0 < ε →
        ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ k : ℕ,
        exp (C*(log (log (d:ℝ)))^(2/3:ℝ)) ≤ (k:ℝ) → ∀ a : ℤ,
        |∑ i : Fin k, if f (a + (i.val:ℤ)*(d:ℤ)) then (1:ℝ) else -1| ≤ ε*k) ∧
      (∀ (C : ℝ), (27*log 2/8)^(1/3:ℝ) < C →
        ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ k : ℕ,
        exp (C*(log (log (d:ℝ)))^(2/3:ℝ)) ≤ (k:ℝ) → ∀ a : ℤ, ∀ b : Bool,
        ∃ i : Fin k, f (a + (i.val:ℤ)*(d:ℤ)) = b) ∧
      (∀ d : ℕ, 1 ≤ d → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ a : ℤ, ∀ b : Bool,
        ∃ i : Fin k, f (a + (i.val:ℤ)*(d:ℤ)) = b) := by
  obtain ⟨f,h⟩ := Num.one_signing
  exact ⟨f,h,h.inverse,h.both,h.both_fixed⟩

#print axioms colours
#print axioms discrepancy_primes
#print axioms integers
end Scales.Convolution
