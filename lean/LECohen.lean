import LEInverse

/-! Cohen's bounded-run question, including the explicit bound for large steps. -/
namespace Scales.Convolution.Num
open Real

private theorem both_of_score {k : ℕ} (hk : 0 < k) (w : Fin k → ℤ) (f : ℤ → Bool)
    (h : |Scales.Balance.score w f| ≤ 1/2*k) :
    ∀ b : Bool, ∃ i : Fin k, f (w i) = b := by
  intro b
  by_contra! hn
  have hv (i : Fin k) : f (w i) = !b := by
    have hi := hn i
    exact Bool.eq_not_of_ne hi
  have he : |Scales.Balance.score w f| = (k:ℝ) := by
    unfold Scales.Balance.score
    simp only [hv,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,abs_mul]
    cases b <;> simp [Scales.Balance.sign]
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  linarith

variable {f : ℤ → Bool}

/-- For every constant above the indicated threshold, every sufficiently
large step sees both signs as soon as the stated length is reached. -/
theorem InfiniteGood.both (h : InfiniteGood f)
    (C : ℝ) (hC : (27 * log 2/8)^(1/3:ℝ) < C) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ k : ℕ,
      exp (C*(log (log (d:ℝ)))^(2/3:ℝ)) ≤ (k:ℝ) → ∀ a : ℤ, ∀ b : Bool,
      ∃ i : Fin k, f (a + (i.val:ℤ)*(d:ℤ)) = b := by
  obtain ⟨d₀,hgood⟩ := h.inverse C hC (1/2) (by norm_num)
  refine ⟨d₀,?_⟩
  intro d hd k hk a
  have hpos : 0 < k := by exact_mod_cast (Real.exp_pos _).trans_le hk
  exact both_of_score hpos _ f (hgood d hd k hk a)

/-- For each positive step there is a uniform finite bound on lengths of
monochromatic progressions, independent of the starting integer. -/
theorem InfiniteGood.both_fixed (h : InfiniteGood f) (d : ℕ) (hd : 1 ≤ d) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ a : ℤ, ∀ b : Bool,
      ∃ i : Fin k, f (a + (i.val:ℤ)*(d:ℤ)) = b := by
  obtain ⟨k₀,hgood⟩ := h.fixed d hd (1/2) (by norm_num)
  refine ⟨k₀+1,?_⟩
  intro k hk a
  exact both_of_score (by omega : 0 < k) _ f (hgood k (by omega) a)

end Scales.Convolution.Num
