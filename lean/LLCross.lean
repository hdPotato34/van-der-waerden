import LLScalar

/-! A small extra phase forces a staircase to be collinear on equal slots. -/
noncomputable section
namespace Scales.Convolution.Stair
open Finset

variable {k : ℕ} {J : Finset (Fin k)}

def cross (i j l : Fin k) (f : Fin k → ℝ) : ℝ :=
  ((j.val:ℝ)-i.val)*(f l - f i) - ((l.val:ℝ)-i.val)*(f j-f i)

theorem cross_int (i j l : Fin k) (f : Fin k → ℤ) :
    ∃ z : ℤ, cross i j l (fun v => (f v:ℝ)) = z := by
  refine ⟨((j.val:ℤ)-i.val)*(f l - f i) - ((l.val:ℤ)-i.val)*(f j-f i), ?_⟩
  simp only [cross, Int.cast_mul, Int.cast_sub, Int.cast_natCast]

private theorem gap (i j : Fin k) : |(j.val:ℝ)-i.val| ≤ k :=
  abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (by positivity)).trans (by exact_mod_cast j.isLt.le),
     (sub_le_self _ (by positivity)).trans (by exact_mod_cast i.isLt.le)⟩

theorem cross_small {i j l : Fin k} {f : Fin k → ℝ} {w : ℝ}
    (_hw : 0 ≤ w) (hj : |f j-f i| ≤ w) (hl : |f l-f i| ≤ w) :
    |cross i j l f| ≤ 2*k*w := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul, add_mul]
  exact add_le_add (mul_le_mul (gap i j) hl (abs_nonneg _) (by positivity))
    (mul_le_mul (gap i l) hj (abs_nonneg _) (by positivity))

theorem cross_floor (i j l : Fin k) (f : Fin k → ℤ) (a d : ℝ)
    (hf : ∀ v, f v = ⌊a+d*(v.val:ℝ)⌋) :
    |cross i j l (fun v => (f v:ℝ))| ≤ 2*k*1 := by
  let y := fun v : Fin k => Int.fract (a+d*(v.val:ℝ))
  have he : cross i j l (fun v => (f v:ℝ)) = -cross i j l y := by
    simp only [cross, y, hf, Int.fract]
    ring
  have hy : ∀ v, |y v-y i| ≤ 1 := by
    intro v
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (Int.fract_nonneg _)).trans (Int.fract_lt_one _).le,
       (sub_le_self _ (Int.fract_nonneg _)).trans (Int.fract_lt_one _).le⟩
  rw [he, abs_neg]
  exact cross_small zero_le_one (hy j) (hy l)

private theorem cast_zero {z : ℤ} (h : |(z:ℝ)| < 1) : z = 0 := by
  by_contra hne
  exact h.not_ge (by exact_mod_cast Int.one_le_abs hne)

theorem cross_zero {i j l : Fin k} {f : Fin k → ℤ} {ρ U : ℝ}
    (hk : 2 ≤ k) (hu : 40*(k:ℝ)^3 < U)
    (hl : 1 ≤ 20*(k:ℝ)^2 * ρ) (hh : 10*(k:ℝ)^2*ρ ≤ 1)
    (he : |cross i j l (fun v => (f v:ℝ))| ≤ 2*k*1)
    (hy : |cross i j l (fun v => Int.fract (ρ * (f v:ℝ)))| ≤ 2*k*(1/U)) :
    cross i j l (fun v => (f v:ℝ)) = 0 := by
  let x := fun v => ρ * (f v:ℝ)
  obtain ⟨z,hz⟩ := cross_int i j l f
  obtain ⟨w,hw⟩ := cross_int i j l (fun v => ⌊x v⌋)
  have hdet : cross i j l (fun v => Int.fract (ρ * (f v:ℝ))) = ρ * (z:ℝ) - w := by
    rw [← hz, ← hw]
    simp only [cross, Int.fract, x]
    ring
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by linarith
  have hk0 : (0:ℝ) < k := by linarith
  have hρ : 0 < ρ := pos_of_mul_pos_right (zero_lt_one.trans_le hl) (by positivity)
  have hu0 : 0 < U := lt_trans (by positivity) hu
  have hδ : 2*k*(1/U) < ρ := by
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ hu0]
    calc
      _ ≤ (2*k:ℝ)*(20*k^2*ρ) := le_mul_of_one_le_right (by positivity) hl
      _ = ρ * (40*k^3) := by ring
      _ < _ := mul_lt_mul_of_pos_left hu hρ
  rw [hz] at he
  rw [hdet] at hy
  have hz1 : |ρ*(z:ℝ)| ≤ ρ*(2*k) := by
    rw [abs_mul, abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left (by simpa using he) hρ.le
  have hw1 : |(w:ℝ)| < 1 := by
    have hw2 := abs_sub_le (w:ℝ) (ρ*(z:ℝ)) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at hw2
    refine hw2.trans_lt ((add_lt_add_of_lt_of_le (hy.trans_lt hδ) hz1).trans ?_)
    have hm : 1+2*(k:ℝ) < 10*(k:ℝ)^2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right hm hρ]
  rw [cast_zero hw1, Int.cast_zero, sub_zero, abs_mul, abs_of_pos hρ] at hy
  have hz0 := cast_zero (show |(z:ℝ)| < 1 from
    (mul_lt_mul_iff_right₀ hρ).mp (by rw [mul_one]; exact hy.trans_lt hδ))
  rw [hz, hz0, Int.cast_zero]


/-- A common bin for the auxiliary phase suffices to recover a real affine
description of the original integer staircase on the selected slots. -/
theorem collinear {f : Fin k → ℤ} {ρ U : ℝ}
    (hk : 2 ≤ k) (hu : 40*(k:ℝ)^3 < U)
    (hl : 1 ≤ 20*(k:ℝ)^2 * ρ) (hh : 10*(k:ℝ)^2*ρ ≤ 1)
    (a d : ℝ) (hf : ∀ v, f v = ⌊a+d*(v.val:ℝ)⌋)
    (hJ : 1 < J.card)
    (hy : ∀ i ∈ J, ∀ j ∈ J,
      ⌊U*Int.fract (ρ*(f i:ℝ))⌋ = ⌊U*Int.fract (ρ*(f j:ℝ))⌋) :
    ∃ a c : ℝ, ∀ l ∈ J, (f l:ℝ) = a+c*(l.val:ℝ) := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hJ
  let y := fun v => Int.fract (ρ*(f v:ℝ))
  have hu0 : 0 < U := lt_trans (by positivity) hu
  have herr (v) (hv : v ∈ J) : |y v - y i| ≤ 1/U := by
    have h : |U*y v - U*y i| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor (hy v hv i hi)
    rw [← mul_sub, abs_mul, abs_of_pos hu0] at h
    rw [le_div_iff₀ hu0, mul_comm]
    exact h.le
  let c := ((f j:ℝ) - f i)/((j.val:ℝ)-i.val)
  refine ⟨(f i:ℝ)-c*(i.val:ℝ), c, ?_⟩
  intro l hl'
  have h := cross_zero hk hu hl hh (cross_floor i j l f a d hf)
    (cross_small (by positivity) (herr j hj) (herr l hl'))
  have hji : (j.val:ℝ)-i.val ≠ 0 := by
    exact sub_ne_zero.mpr (fun e => hij (Fin.ext (Nat.cast_injective e.symm)))
  unfold cross at h
  unfold c
  field_simp
  linarith

end Scales.Convolution.Stair
