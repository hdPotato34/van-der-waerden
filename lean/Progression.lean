import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Progression averages and Gowers norms

All averages include the zero common difference. Slots are indexed by a
finset, so the induction can discard any slot other than the distinguished
one. Only differences from the distinguished slope need to be units.
-/

noncomputable section
namespace Scales.Upper.Progression
open Finset
open scoped BigOperators ComplexConjugate

variable {F I : Type} [CommRing F] [Fintype F]

def deriv (h : F) (f : F → ℂ) (x : F) := f x * conj (f (x + h))

/-- Recursive real part of the cube average. At positive orders this
is the Gowers uniformity norm raised to the number of vertices. -/
def moment : ℕ → (F → ℂ) → ℝ
  | 0, f => (𝔼 x, f x).re
  | n + 1, f => 𝔼 h, moment n (deriv h f)

def gowers (n : ℕ) (f : F → ℂ) : ℝ :=
  moment n f ^ (((2 ^ n : ℕ) : ℝ)⁻¹)

def forms (S : Finset I) (a : I → F) (g : I → F → ℂ) : ℂ :=
  𝔼 x, 𝔼 y, ∏ j ∈ S, g j (x + a j * y)

private lemma mean_sq (f : F → ℝ) : (𝔼 x, f x) ^ 2 ≤ 𝔼 x, f x ^ 2 := by
  simpa only [one_mul, one_pow, Fintype.expect_const] using
    expect_mul_sq_le_sq_mul_sq univ (fun _ : F => (1 : ℝ)) f

private lemma mean_pow (n : ℕ) (f : F → ℝ) :
    (𝔼 x, f x) ^ (2 ^ n) ≤ 𝔼 x, f x ^ (2 ^ n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ' (2 : ℕ) n, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (mean_sq f) _).trans (ih (fun x => f x ^ 2))

private lemma weighted_cs (w u : F → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) :
    ‖𝔼 x, w x * u x‖ ^ 2 ≤ 𝔼 x, ‖u x‖ ^ 2 := by
  have h : ‖𝔼 x, w x * u x‖ ≤ 𝔼 x, ‖u x‖ := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply expect_le_expect
    intro x _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw x)
  exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans (mean_sq _)

private lemma shift_square (u : F → ℂ) :
    ‖𝔼 y, u y‖ ^ 2 = 𝔼 h, 𝔼 y, (u y * conj (u (y + h))).re := by
  have hc : conj (𝔼 y, u y) = 𝔼 y, conj (u y) := by
    simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
    ← Complex.mul_conj, hc, Fintype.expect_mul_expect, Complex.re_expect]
  rw [expect_comm univ univ (fun h y => (u y * conj (u (y + h))).re)]
  apply expect_congr rfl
  intro y _
  rw [Complex.re_expect]
  exact (Fintype.expect_equiv (Equiv.addLeft y) _ _ (fun _ => rfl)).symm

/-- Positive-order cube moments are nonnegative for every complex input. -/
theorem moment_nonneg (n : ℕ) (f : F → ℂ) : 0 ≤ moment (n + 1) f := by
  induction n generalizing f with
  | zero =>
    simp only [moment, deriv, Complex.re_expect]
    rw [← shift_square]
    exact sq_nonneg _
  | succ n ih =>
    rw [moment]
    exact expect_nonneg fun h _ => ih (deriv h f)

/-- Use the value of the discarded form as first coordinate. -/
private lemma shear (b : F) (f : F → F → ℂ) :
    (𝔼 x, 𝔼 y, f x y) = 𝔼 t, 𝔼 y, f (t - b * y) y := by
  rw [expect_comm _ _ f, expect_comm _ _ (fun t y => f (t - b * y) y)]
  apply expect_congr rfl
  intro y _
  exact (Fintype.expect_equiv (Equiv.subRight (b * y)) _ _ (fun _ => rfl)).symm

/-- One elimination step. Each surviving factor is differentiated in
its own direction while all earlier differences are held fixed. -/
theorem eliminate [DecidableEq I] (S : Finset I) (a : I → F) (g : I → F → ℂ)
    (j : I) (hj : j ∉ S) (hw : ∀ t, ‖g j t‖ ≤ 1) :
    ‖forms (insert j S) a g‖ ^ 2 ≤ 𝔼 h,
      (forms S a (fun l => deriv ((a l - a j) * h) (g l))).re := by
  let u (t y : F) := ∏ l ∈ S, g l (t - a j * y + a l * y)
  have he : forms (insert j S) a g = 𝔼 t, g j t * 𝔼 y, u t y := by
    unfold forms
    rw [shear (a j)]
    apply expect_congr rfl
    intro t _
    rw [mul_expect]
    simp only [prod_insert hj, sub_add_cancel, u]
  rw [he]
  apply (weighted_cs (g j) (fun t => 𝔼 y, u t y) hw).trans
  simp only [shift_square]
  rw [expect_comm]
  apply le_of_eq
  apply expect_congr rfl
  intro h _
  unfold forms
  rw [shear (a j), Complex.re_expect]
  apply expect_congr rfl
  intro t _
  rw [Complex.re_expect]
  apply expect_congr rfl
  intro y _
  simp only [u, map_prod, ← prod_mul_distrib, deriv]
  congr 1
  apply prod_congr rfl
  intro l _
  rw [show t - a j * (y + h) + a l * (y + h) =
    t - a j * y + a l * y + (a l - a j) * h by ring]

private lemma unit_mean {c : F} (hc : IsUnit c) (f : F → ℝ) :
    (𝔼 h, f (c * h)) = 𝔼 h, f h := by
  obtain ⟨u, rfl⟩ := hc
  exact Fintype.expect_equiv (Units.mulLeft u) _ _ fun _ => rfl

/-- At order zero we keep the real part with its sign. This is
essential when averaging the first derivative of a single function. -/
private lemma bound_aux [DecidableEq I] (S : Finset I) (i : I) (hi : i ∉ S)
    (a : I → F) (g : I → F → ℂ)
    (ha : ∀ j ∈ S, IsUnit (a i - a j))
    (hg : ∀ j ∈ S, ∀ x, ‖g j x‖ ≤ 1) :
    (forms (insert i S) a g).re ^ (2 ^ S.card) ≤ moment S.card (g i) ∧
    (S.Nonempty → ‖forms (insert i S) a g‖ ^ (2 ^ S.card) ≤ moment S.card (g i)) := by
  induction S using Finset.induction_on generalizing g with
  | empty =>
    have he : forms (insert i ∅) a g = 𝔼 t, g i t := by
      unfold forms
      rw [shear (a i)]
      simp only [prod_insert (notMem_empty i), prod_empty, mul_one, sub_add_cancel,
        Fintype.expect_const]
    rw [he]
    simp [moment]
  | @insert j S hj ih =>
    obtain ⟨hij, hiS⟩ := not_or.mp (mt mem_insert.mpr hi)
    have hj' : j ∉ insert i S := fun h => (mem_insert.mp h).elim (Ne.symm hij) hj
    let d (h : F) (l : I) := deriv ((a l - a j) * h) (g l)
    have hd (h : F) (l : I) (hl : l ∈ S) (x : F) : ‖d h l x‖ ≤ 1 := by
      have H := hg l (mem_insert_of_mem hl)
      unfold d deriv
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (H _)).trans (H _)
    let L (h : F) := (forms (insert i S) a (d h)).re
    have hstep : ‖forms (insert i (insert j S)) a g‖ ^ 2 ≤ 𝔼 h, L h := by
      rw [insert_comm]
      exact eliminate _ _ _ _ hj' (hg j (mem_insert_self ..))
    have H : ‖forms (insert i (insert j S)) a g‖ ^ (2 ^ (S.card + 1)) ≤
        moment (S.card + 1) (g i) := by
      rw [pow_succ' (2 : ℕ) S.card, pow_mul]
      apply (pow_le_pow_left₀ (sq_nonneg _) hstep _).trans
      apply (mean_pow S.card L).trans
      rw [moment, ← unit_mean (ha j (mem_insert_self ..)) (fun h => moment S.card (deriv h (g i)))]
      apply expect_le_expect
      intro h _
      exact (ih hiS (d h) (fun l hl => ha l (mem_insert_of_mem hl)) (hd h)).1
    rw [card_insert_of_notMem hj]
    refine ⟨?_, fun _ => H⟩
    apply le_trans _ H
    rw [pow_succ' (2 : ℕ) S.card, pow_mul, pow_mul]
    apply pow_le_pow_left₀ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

/-- Generalized von Neumann inequality for a family of two-variable
linear forms over a finite commutative ring. -/
theorem forms_bound [DecidableEq I] (S : Finset I) (i : I) (hi : i ∉ S)
    (hS : S.Nonempty) (a : I → F) (g : I → F → ℂ)
    (ha : ∀ j ∈ S, IsUnit (a i - a j))
    (hg : ∀ j ∈ S, ∀ x, ‖g j x‖ ≤ 1) :
    ‖forms (insert i S) a g‖ ≤ gowers S.card (g i) := by
  have h := (bound_aux S i hi a g ha hg).2 hS
  have h0 := (pow_nonneg (norm_nonneg _) _).trans h
  unfold gowers
  rw [Real.le_rpow_inv_iff_of_pos (norm_nonneg _) h0 (by positivity), Real.rpow_natCast]
  exact h


section Prime
variable {k p : ℕ} [Fact p.Prime]

private lemma slope_unit (hkp : k ≤ p) (i j : Fin k) (hji : j ≠ i) :
    IsUnit ((i.val : ZMod p) - j.val) := by
  let d := (i.val : ZMod p) - j.val
  have hd : d ≠ 0 := by
    intro h
    have hh := (ZMod.natCast_eq_natCast_iff' i.val j.val p).mp (sub_eq_zero.mp h)
    rw [Nat.mod_eq_of_lt (i.isLt.trans_le hkp), Nat.mod_eq_of_lt (j.isLt.trans_le hkp)] at hh
    exact hji (Fin.ext hh.symm)
  have hc : d.val.Coprime p := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ((ZMod.val_ne_zero d).mpr hd)) d.val_lt
  have hu := (ZMod.isUnit_iff_coprime d.val p).mpr hc
  rw [ZMod.natCast_zmod_val] at hu
  exact hu

/-- The k-term arithmetic progression bound. No hypothesis on the size
of the function in slot i is needed. -/
theorem ap_bound (hk : 2 ≤ k) (hkp : k ≤ p) (i : Fin k) (g : Fin k → ZMod p → ℂ)
    (hg : ∀ j, j ≠ i → ∀ x, ‖g j x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, ∏ j, g j (x + (j.val : ZMod p) * y)‖ ≤ gowers (k - 1) (g i) := by
  have hc : (univ.erase i).card = k - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hs : (univ.erase i).Nonempty := by
    rw [← card_pos, hc]
    omega
  have H := forms_bound (univ.erase i) i (notMem_erase _ _) hs
    (fun j => (j.val : ZMod p)) g
    (fun j hj => slope_unit hkp i j (mem_erase.mp hj).1)
    (fun j hj => hg j (mem_erase.mp hj).1)
  rw [insert_erase (mem_univ _), hc] at H
  exact H


/-- The real completion function for the other slots. -/
def completion (i : Fin k) (g : Fin k → ZMod p → ℝ) (t : ZMod p) : ℝ :=
  𝔼 y, ∏ j ∈ univ.erase i, g j (t + ((j.val : ZMod p) - i.val) * y)

/-- A change of base point turns the progression average into a pairing
with the completion function. The test input can be complex. -/
theorem completion_pairing (i : Fin k) (g : Fin k → ZMod p → ℝ) (f : ZMod p → ℂ) :
    (𝔼 x, 𝔼 y, ∏ j : Fin k, (if j = i then f else fun t => (g j t : ℂ))
      (x + (j.val : ZMod p) * y)) = 𝔼 t, f t * (completion i g t : ℂ) := by
  rw [shear (i.val : ZMod p)]
  apply expect_congr rfl
  intro t _
  unfold completion
  rw [Complex.ofReal_expect, mul_expect]
  apply expect_congr rfl
  intro y _
  rw [← mul_prod_erase _ _ (mem_univ i), ite_eq_left rfl, sub_add_cancel, Complex.ofReal_prod]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [ite_eq_right (mem_erase.mp hj).1]
  rw [show t - (i.val : ZMod p) * y + j.val * y =
    t + ((j.val : ZMod p) - i.val) * y by ring]

/-- The test has range [0,1] and pairs against arbitrary functions at
cost at most their Gowers uniformity norm of order k - 1. -/
theorem completion_test (hk : 2 ≤ k) (hkp : k ≤ p) (i : Fin k) (g : Fin k → ZMod p → ℝ)
    (hg : ∀ j, j ≠ i → ∀ x, g j x ∈ Set.Icc (0 : ℝ) 1) :
    (∀ t, completion i g t ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ f : ZMod p → ℂ, ‖𝔼 t, f t * (completion i g t : ℂ)‖ ≤ gowers (k - 1) f) := by
  constructor
  · intro t
    constructor
    · apply expect_nonneg
      intro y _
      exact prod_nonneg fun j hj => (hg j (mem_erase.mp hj).1 _).1
    · apply expect_le univ_nonempty
      intro y _
      exact prod_le_one₀ (fun j hj => (hg j (mem_erase.mp hj).1 _).1)
        (fun j hj => (hg j (mem_erase.mp hj).1 _).2)
  · intro f
    rw [← completion_pairing]
    have H := ap_bound hk hkp i
      (fun j => if j = i then f else fun t => (g j t : ℂ)) (by
        intro j hj x
        rw [ite_eq_right hj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg j hj x).1]
        exact (hg j hj x).2)
    rw [ite_eq_left rfl] at H
    exact H

end Prime

#print axioms moment_nonneg
#print axioms eliminate
#print axioms forms_bound
#print axioms ap_bound
#print axioms completion_pairing
#print axioms completion_test

end Scales.Upper.Progression
