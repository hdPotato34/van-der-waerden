import DRealDensity

/-! Public statement using only the natural numbers, finite sets and
colourings, and the real logarithm. The same constant works in both
conclusions. -/
namespace Scales.Double
open Real Finset

theorem arithmetic_progressions :
    ∃ C : ℕ, ∀ k r : ℕ, 3 ≤ k → 2 ≤ r →
      (∀ N : ℕ, (k:ℝ)^C * log (2*r)^2 ≤ log (log N) →
        ∀ S : Finset ℕ, S ⊆ range N → 1/(r:ℝ) ≤ (S.card:ℝ)/N →
        ∃ a d : ℕ, 0 < d ∧ ∀ j : ℕ, j < k → a+j*d ∈ S) ∧
      (∃ N : ℕ, k ≤ N ∧ log (log N) ≤ (k:ℝ)^C * log (2*r)^2 ∧
        ∀ χ : Fin N → Fin r, ∃ a d : ℕ, 0 < d ∧ a+(k-1)*d < N ∧
          ∃ b : Fin r, ∀ j : Fin k, ∃ hj : a+j.val*d < N, χ ⟨a+j.val*d,hj⟩ = b) := by
  refine ⟨128,fun k r hk hr => ⟨?_,?_⟩⟩
  · intro N hN S hS hd
    have h : (k:ℝ)^127 * log (2*r)^2 ≤ log (log N) := by
      apply le_trans _ hN
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        (by exact_mod_cast (show 1 ≤ k by omega)) (by decide)) (sq_nonneg _)
    obtain ⟨x,d,hp,hh⟩ := density hk hr h S hS hd
    exact ⟨x,d,hp,fun j hj => hh ⟨j,hj⟩⟩
  · have h := interval hk hr
    obtain ⟨a,d,hd,he,_⟩ := h (fun _ => ⟨0,by omega⟩)
    have hl := Nat.le_mul_of_pos_right (k-1) hd
    exact ⟨_,by omega,van_der_waerden hk hr,h⟩

#print axioms arithmetic_progressions
end Scales.Double
