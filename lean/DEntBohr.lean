import DEntSmooth

/-!
# From signed span to almost periods
-/

noncomputable section
namespace Scales.Double.Entropy
open Scales.Double.Delete Finset Scales.Upper.Fourier Real
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p]
local notation "F" => ZMod p
variable {A B : ZMod p → ℝ} {β : ℝ} {H : ℕ}

variable {d : ZMod p} {s : Finset (ZMod p)} {ε : ℝ}

theorem phase_sum (hε : 0 ≤ ε) (hd : ∀ r ∈ s, ‖χ (r*d) - 1‖ ≤ ε)
    (t : Finset F) (ht : t ⊆ s) :
    ‖χ ((∑ r ∈ t, r)*d) - 1‖ ≤ (s.card:ℝ) * ε := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ht)) hε)
  induction t using Finset.induction_on with
  | empty => simp
  | @insert r t hr ih =>
    rw [sum_insert hr, add_mul, χ_add, card_insert_of_notMem hr, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    have h : ‖χ (r*d) * (χ ((∑ x ∈ t, x)*d) - 1)‖ ≤ (t.card:ℝ) * ε := by
      rw [norm_mul, norm_χ, one_mul]
      exact ih ((subset_insert _ _).trans ht)
    apply le_trans _ (add_le_add h (hd r (ht (mem_insert_self _ _))))
    apply le_trans _ (norm_add_le _ _)
    rw [mul_sub, mul_one, sub_add_sub_cancel]

theorem phase_span (hε : 0 ≤ ε) (hd : ∀ r ∈ s, ‖χ (r*d) - 1‖ ≤ ε)
    {r : F} (hr : SignedSpan s r) :
    ‖χ (r*d) - 1‖ ≤ 2 * s.card * ε := by
  obtain ⟨u,hu,v,hv,rfl⟩ := hr
  rw [two_mul, add_mul]
  apply le_trans _ (add_le_add (phase_sum hε hd u hu) (phase_sum hε hd v hv))
  rw [← one_mul ‖χ ((_ - _)*d) - 1‖, ← norm_χ ((∑ r ∈ v, r)*d), ← norm_mul,
    mul_sub, ← χ_add, ← add_mul, add_sub_cancel, mul_one]
  rw [norm_sub_rev (χ ((∑ r ∈ v, r)*d)) 1]
  apply le_trans _ (norm_add_le _ _)
  rw [sub_add_sub_cancel]

theorem shift_series {c : F → ℂ} (hε : 0 ≤ ε) (hd : ∀ r ∈ s, ‖χ (r*d) - 1‖ ≤ ε)
    (hs : ∀ r, c r ≠ 0 → SignedSpan s r) (x : F) :
    |(series c (x+d)).re - (series c x).re| ≤ (∑ r, ‖c r‖) * (2 * s.card * ε) := by
  rw [← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  rw [series, series, ← sum_sub_distrib, sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro r _
  by_cases hr : c r = 0
  · simp [hr]
  rw [mul_add, χ_add, ← mul_assoc, ← mul_sub_one, norm_mul, norm_mul, norm_χ, mul_one]
  exact mul_le_mul_of_nonneg_left (phase_span hε hd (hs r hr)) (norm_nonneg _)

theorem shift_l1 {f g : F → ℝ} {L M : ℝ} (h : (𝔼 x, |f x - g x|) ≤ L)
    (hd : ∀ x, |g (x+d) - g x| ≤ M) :
    (𝔼 x, |f (x+d) - f x|) / 2 ≤ L + M/2 := by
  have h' : (𝔼 x, |f (x+d) - g (x+d)|) ≤ L :=
    (Fintype.expect_equiv (Equiv.addRight d) _ (fun x => |f x - g x|) (fun _ => rfl)).trans_le h
  have he : (𝔼 x, |f (x+d) - f x|) ≤ L + M + L := by
    apply le_trans _ (add_le_add (add_le_add h' (expect_le univ_nonempty (fun x _ => hd x))) h)
    rw [← expect_add_distrib, ← expect_add_distrib]
    apply expect_le_expect
    intro x _
    rw [abs_sub_comm (f x)]
    exact (abs_sub_le _ (g x) _).trans (add_le_add (abs_sub_le _ _ _) le_rfl)
  linarith

end Scales.Double.Entropy
