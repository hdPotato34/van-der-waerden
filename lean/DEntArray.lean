import DEntMark

/-!
# Conditional arrays and smoothing in physical space
-/

noncomputable section
namespace Scales.Double.Entropy
open Finset Scales.Upper.Fourier
open scoped ComplexConjugate

variable {p : ℕ} [NeZero p] {A B : Type} [Fintype A] [Fintype B]
local notation "F" => ZMod p
variable {μ : ZMod p × A → ℝ} {j : ℕ}
open scoped Classical BigOperators

variable {P Q : (ZMod p × A) × B → ℝ} {K : ZMod p → ℝ}

def flag (a : F → A) (i : A) (x : F) : ℝ := if a x = i then 1 else 0

def conditional (a : F → A) (b : F → B) (i : A) (k : B) (x : F) : ℝ :=
  𝔼 v, flag a i (x-v) * flag b k v

def array (P : (F × A) × B → ℝ) (i : A) (k : B) (x : F) : ℝ := p * P ((x,i),k)

def iterateConv (K : F → ℝ) (P : (F × A) × B → ℝ) : ℕ → (F × A) × B → ℝ
  | 0 => P
  | n+1 => conv K (iterateConv K P n)

omit [Fintype A] [Fintype B] in
theorem array_joint (a : F → A) (b : F → B) :
    array (joint (mark a) (mark b)) = conditional a b := by
  funext i k x
  rw [array, joint, conditional, Fintype.expect_eq_sum_div_card, ZMod.card, sum_over, mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [mark, draw, flag]
  split <;> split <;> simp [NeZero.ne (p:ℝ)]

theorem array_l1 (P Q : (F × A) × B → ℝ) :
    (𝔼 x, ∑ i, ∑ k, |array P i k x - array Q i k x|) =
      ∑ z, |P z - Q z| := by
  simp only [array, ← mul_sub, abs_mul, Nat.abs_cast, ← mul_sum]
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, ← mul_sum,
    mul_div_cancel_left₀ _ (NeZero.ne (p:ℝ)),
    Fintype.sum_prod_type (α₁ := F × A), Fintype.sum_prod_type (α₁ := F)]

theorem conv_contract (h : Law K) (P Q : (F × A) × B → ℝ) :
    ∑ z, |conv K P z - conv K Q z| ≤ ∑ z, |P z - Q z| := by
  simp only [conv, ← sum_sub_distrib, ← mul_sub]
  apply (sum_le_sum (fun z _ => abs_sum_le_sum_abs _ _)).trans
  rw [sum_comm]
  have he (d : F) :
      (∑ z : (F × A) × B, |P ((z.1.1-d,z.1.2),z.2) - Q ((z.1.1-d,z.1.2),z.2)|) =
      ∑ z, |P z - Q z| :=
    Fintype.sum_equiv (((Equiv.subRight d).prodCongr (Equiv.refl A)).prodCongr
      (Equiv.refl B)) _ _ fun _ => rfl
  simp only [abs_mul, abs_of_nonneg (h.nn _), ← mul_sum, he, ← sum_mul, h.total, one_mul,
    le_refl]

theorem iterate_l1 (h : Law K) (P : (F × A) × B → ℝ) (n : ℕ) :
    ∑ z, |P z - iterateConv K P n z| ≤ n * (∑ z, |P z - conv K P z|) := by
  induction n with
  | zero => simp [iterateConv]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * _ : ℝ)]
    simp only [iterateConv]
    apply le_trans _ (add_le_add le_rfl ((conv_contract h P (iterateConv K P n)).trans ih))
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ => abs_sub_le _ _ _

theorem array_smooth (a : F → A) (b : F → B) {m : ℕ} (hm : 0 < m)
    {M : ℝ} (hb : Real.log (Fintype.card B) ≤ M) (n : ℕ) :
    (𝔼 x, ∑ i, ∑ k, |conditional a b i k x -
      array (iterateConv (smooth (mark a) m) (joint (mark a) (mark b)) n) i k x|) ≤
      n * (2 * Real.sqrt (M / (2*m))) := by
  rw [← array_joint, array_l1]
  apply (iterate_l1 (smooth_law (mark_law a) hm) _ n).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h := (canonical_tv (mark_law a) (mark_law b) hm).trans
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ((mark_cost b).trans hb) (by positivity)))
  unfold tv at h
  linarith

end Scales.Double.Entropy
