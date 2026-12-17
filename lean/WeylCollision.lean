import WeylDifference

/-! A kernel made from the square of a finite character sum. The weight
of the zero frequency is at least the reciprocal of the number of labels,
by Cauchy–Schwarz on the sizes of the fibres. -/

namespace Scales.Upper.Weyl
open Finset
open scoped Real ComplexConjugate

variable {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq Y]

private theorem collisions (g : I → Y) :
    (Fintype.card I : ℝ)^2 ≤ (Fintype.card Y : ℝ) *
      (∑ i, ∑ j, if g j = g i then (1 : ℝ) else 0) := by
  let f := fun y => ((univ.filter (fun i => g i = y)).card : ℝ)
  have hs : ∑ y, f y = (Fintype.card I : ℝ) := by
    unfold f
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (s := univ) (t := univ)
      (f := g) (fun _ _ => mem_univ _), card_univ]
  have he : (∑ i, ∑ j, if g j = g i then (1 : ℝ) else 0) = ∑ y, f y^2 := by
    simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    change ∑ i, f (g i) = _
    rw [← sum_fiberwise' univ g f]
    simp only [sum_const, nsmul_eq_mul, sq, f]
  rw [he]
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, card_univ, mul_one, hs] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : Y => (1:ℝ)) f

omit [Fintype Y] [DecidableEq Y] in
private theorem energy (c : I → ℝ) (k M : ℕ) :
    (∑ i, ∑ j, (expSum (fun n => (c i - c j)*(n:ℝ)^k) M).re) =
      ∑ n ∈ range M, ‖∑ i, phase (c i * ((n+1 : ℕ) : ℝ)^k)‖^2 := by
  have hnorm (f : I → ℂ) : ‖∑ i, f i‖^2 = ∑ i, ∑ j, (f i * conj (f j)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
      map_sum, sum_mul_sum]
    simp only [Complex.re_sum]
  simp only [expSum, sub_mul, phase_sub, Complex.re_sum]
  simp_rw [hnorm]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext i
    rw [sum_comm]

/-- If the character sum stays small at every point, a pair of labels
has a negative correlation of comparable size. -/
theorem detect_pair [Nonempty I] {k M : ℕ} {C : ℝ} (g : I → Y) (c : Y → ℝ)
    (hM : 1 ≤ M) (hc : 0 < C) (hy : 2*(Fintype.card Y:ℝ)*C < 1)
    (hu : ∀ n : ℕ, 1 ≤ n → n ≤ M →
      ‖∑ i, phase (c (g i) * (n:ℝ)^k)‖^2 ≤ C * (Fintype.card I:ℝ)^2) :
    ∃ i j, (expSum (fun n => (c (g i) - c (g j))*(n:ℝ)^k) M).re ≤ -(C*M) := by
  by_contra hh
  let D := ∑ i, ∑ j, if g j = g i then (1:ℝ) else 0
  let A := fun i j => (expSum (fun n => (c (g i) - c (g j))*(n:ℝ)^k) M).re
  have hl (i j : I) : (if g j = g i then (1:ℝ) else 0) * M ≤ A i j + C*M := by
    split
    next he =>
      have h : A i j = M := by simp [A, he, expSum, phase]
      rw [h, one_mul]
      exact le_add_of_nonneg_right (by positivity)
    next =>
      have h : -(C*M) < A i j := lt_of_not_ge (fun h => hh ⟨i,j,h⟩)
      linarith
  have hs : D * M ≤ (∑ i, ∑ j, A i j) + (Fintype.card I:ℝ)^2*(C*M) := calc
    _ ≤ ∑ i, ∑ j, (A i j + C*M) := by
      simp only [D, sum_mul]
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => hl i j
    _ = _ := by simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; ring
  have he : (∑ i, ∑ j, A i j) ≤ M*(C*(Fintype.card I:ℝ)^2) := by
    unfold A
    rw [energy (fun i => c (g i))]
    apply (sum_le_sum (s := range M) (fun n hn => hu (n+1) (Nat.succ_pos n)
      (mem_range.mp hn))).trans
    rw [sum_const, card_range, nsmul_eq_mul]
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hd : D ≤ 2*C*(Fintype.card I:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ hm
    linarith only [hs,he]
  have h := (collisions g).trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
  have hpos : 0 < (Fintype.card I:ℝ)^2 := by positivity
  linarith only [h, mul_lt_mul_of_pos_right hy hpos]

theorem separated_of_negative {k M : ℕ} {θ : ℝ} (hM : 1 ≤ M)
    (h : (expSum (fun n => θ*(n:ℝ)^k) M).re < 0) (b : ℤ) :
    1 / (8 * (M:ℝ)^k) ≤ |θ-b| := by
  by_contra! hh
  apply (not_le_of_gt h)
  unfold expSum
  rw [Complex.re_sum]
  apply sum_nonneg
  intro n hn
  let m := n+1
  have hm : (m:ℝ) ≤ M := by exact_mod_cast (show m ≤ M from mem_range.mp hn)
  have hp : (0:ℝ) < M := by exact_mod_cast hM
  have hx : |(θ-b)*(m:ℝ)^k| ≤ 1/8 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (m:ℝ)^k by positivity)]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm k) (abs_nonneg _)).trans
    rw [lt_div_iff₀ (by positivity)] at hh
    linarith
  have hphase : phase (θ*(m:ℝ)^k) = phase ((θ-b)*(m:ℝ)^k) := by
    have hi (z : ℤ) : phase z = 1 := by
      unfold phase
      rw [show Complex.I * ((2*π*(z:ℝ) : ℝ):ℂ) = z*(2*π*Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [sub_mul, phase_sub, show (b:ℝ)*(m:ℝ)^k = ((b*(m:ℤ)^k : ℤ):ℝ) by push_cast; rfl,
      hi, map_one, mul_one]
  rw [hphase, phase, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  apply Real.cos_nonneg_of_mem_Icc
  apply abs_le.mp
  rw [abs_mul, abs_of_pos (show 0 < 2*π by positivity)]
  nlinarith [Real.pi_pos]

#print axioms detect_pair
#print axioms separated_of_negative

end Scales.Upper.Weyl
