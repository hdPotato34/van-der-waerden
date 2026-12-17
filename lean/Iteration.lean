import IntervalStep

/-! Iteration of the relative density increment on natural number intervals. -/

namespace Scales.Upper.Iteration
open Finset IntervalStep

/-- Pull back the intersection along the affine parametrization of the cell.
An increasing progression in the pullback would have positive step in A. -/
theorem rescale {k : ℕ} {S A : Finset ℕ} (hS : Ordinary S)
    (hf : ∀ x d : ℕ, 0 < d → (∀ j : Fin k, x + j.val*d ∈ A) → False) :
    ∃ T : Finset ℕ, T ⊆ range S.card ∧ T.card = (S ∩ A).card ∧
      ∀ x d : ℕ, 0 < d → (∀ j : Fin k, x + j.val*d ∈ T) → False := by
  obtain ⟨a, b, l, hb, rfl⟩ := hS
  have hinj : Function.Injective (fun j : ℕ => a + j*b) := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel h)
  refine ⟨(range l).filter (fun j => a + j*b ∈ A), ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_range]
    exact filter_subset _ _
  · rw [← filter_mem_eq_inter, filter_image, card_image_of_injective _ hinj]
  · intro x d hd hx
    apply hf (a + x*b) (d*b) (Nat.mul_pos hd hb)
    intro j
    rw [add_assoc, ← mul_assoc, ← add_mul]
    exact (mem_filter.mp (hx j)).2

private theorem length_pos {n m : ℕ} {B D : ℝ} (hB : 0 < B) (hD : 1 ≤ D)
    (hn : D^m * B ≤ Real.log n) : (0 : ℝ) < n := by
  have h : 0 < Real.log n := hB.trans_le ((le_mul_of_one_le_left hB.le (one_le_pow₀ hD)).trans hn)
  exact lt_of_le_of_ne (Nat.cast_nonneg n) (fun he => by simp [← he] at h)

variable (k r n m : ℕ) (B D : ℝ) (hk : 3 ≤ k) (hr : 2 ≤ r) (hB : 0 < B)
  (hD : 1 ≤ D) (hgain : (r : ℝ) < gain k ^ m)
  (hstep : ∀ t : ℕ, B ≤ Real.log t → ∀ A : Finset ℕ, A ⊆ range t →
    (∀ x d : ℕ, 0 < d → (∀ j : Fin k, x + j.val*d ∈ A) → False) →
    1/(r : ℝ) ≤ (A.card : ℝ)/t →
    ∃ S : Finset ℕ, S ⊆ range t ∧ Ordinary S ∧ Real.exp (Real.log t / D) ≤ (S.card : ℝ) ∧
      gain k * ((A.card : ℝ)/t) * S.card < ((S ∩ A).card : ℝ))
  (hn : D^m * B ≤ Real.log n)

include hk hr hB hD hgain hstep hn

/-- The logarithmic length budget allows m increments before the threshold
B is reached. The density after m increments would exceed one. -/
theorem density (A : Finset ℕ) (hA : A ⊆ range n) (hd : 1/(r : ℝ) ≤ (A.card : ℝ)/n) :
    ∃ x d : ℕ, 0 < d ∧ ∀ j : Fin k, x + j.val*d ∈ A := by
  by_contra h
  have hf : ∀ x d : ℕ, 0 < d → (∀ j : Fin k, x + j.val*d ∈ A) → False :=
    fun x d hd' hx => h ⟨x, d, hd', hx⟩
  clear h
  have hg : 1 ≤ gain k := (gain_bounds (k := k) (by omega)).1
  have hg0 := zero_le_one.trans hg
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  suffices hu : gain k ^ m * ((A.card : ℝ)/n) ≤ 1 by
    have hgt : 1 < gain k ^ m * (1/(r : ℝ)) := by
      rw [← mul_div_assoc, mul_one, lt_div_iff₀ hr0, one_mul]
      exact hgain
    exact (not_lt_of_ge hu) (hgt.trans_le (mul_le_mul_of_nonneg_left hd (pow_nonneg hg0 m)))
  clear hgain
  induction m generalizing n A with
  | zero =>
    rw [pow_zero, one_mul, div_le_iff₀ (length_pos hB hD hn), one_mul]
    exact_mod_cast (card_le_card hA).trans_eq (card_range n)
  | succ m ih =>
    have ht := (le_mul_of_one_le_left hB.le (one_le_pow₀ hD)).trans hn
    obtain ⟨S, _, hS, hlen, hinc⟩ := hstep n ht A hA hf hd
    obtain ⟨T, hT, hcard, hfree⟩ := rescale hS hf
    have hpos := (Real.exp_pos _).trans_le hlen
    have hnext : D^m * B ≤ Real.log S.card := by
      apply le_trans _ ((Real.le_log_iff_exp_le hpos).mpr hlen)
      rw [le_div_iff₀ (zero_lt_one.trans_le hD), mul_right_comm, ← pow_succ]
      exact hn
    have hraise : gain k * ((A.card : ℝ)/n) ≤ (T.card : ℝ)/S.card := by
      rw [hcard, le_div_iff₀ hpos]
      exact hinc.le
    have hd' := hd.trans ((le_mul_of_one_le_left (by positivity) hg).trans hraise)
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hraise (pow_nonneg hg0 m)).trans
      (ih S.card hnext T hT hd' hfree)

/-- Apply the density result to a largest colour class in [0,n). -/
theorem colouring (c : ℕ → Fin r) :
    ∃ x d : ℕ, 0 < d ∧ ∀ j : Fin k, x + j.val*d < n ∧ c (x + j.val*d) = c x := by
  let F := fun i : Fin r => (range n).filter (fun x => c x = i)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have : NeZero r := ⟨by omega⟩
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => (F i).card) univ_nonempty
  have hc : n ≤ r * (F i).card := calc
    n = (range n).card := (card_range n).symm
    _ = ∑ a, (F a).card := card_eq_sum_card_fiberwise (f := c) (fun _ _ => mem_univ _)
    _ ≤ ∑ _a : Fin r, (F i).card := sum_le_sum hi
    _ = _ := by simp
  have hd : 1/(r : ℝ) ≤ ((F i).card : ℝ)/n := by
    rw [div_le_div_iff₀ hr0 (length_pos hB hD hn), one_mul, mul_comm]
    exact_mod_cast hc
  obtain ⟨x, d, hd', hx⟩ := density k r n m B D hk hr hB hD hgain hstep hn (F i)
    (filter_subset _ _) hd
  have hx0 : c x = i := by simpa using (mem_filter.mp (hx ⟨0, by omega⟩)).2
  refine ⟨x, d, hd', fun j => ?_⟩
  obtain ⟨hj, he⟩ := mem_filter.mp (hx j)
  exact ⟨mem_range.mp hj, he.trans hx0.symm⟩

#print axioms rescale
#print axioms density
#print axioms colouring

end Scales.Upper.Iteration
