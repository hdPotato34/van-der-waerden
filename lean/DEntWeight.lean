import DEntSmooth

/-!
# Prescribing one side of a convolution

An arbitrary nonnegative bounded weight becomes a marked law with the
unit alphabet. Its deficit and Fourier square mass are both controlled
by the reciprocal of its mean.
-/

noncomputable section
namespace Scales.Double.Entropy
open Scales.Double.Delete Finset Scales.Upper.Fourier Real
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p]
local notation "F" => ZMod p
variable {A B : ZMod p → ℝ} {β : ℝ} {H : ℕ}

def UnitWeight (f : F → ℝ) (β : ℝ) :=
  (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ β ≤ 𝔼 x, f x

def normal (A : F → ℝ) (x : F) := A x / (𝔼 z, A z)

def weighted (A : F → ℝ) (z : F × Unit) := normal A z.1 / p

def biasedConv (A B : F → ℝ) := prodConv (normal B) (normal A)

theorem normal_avg (h : UnitWeight A β) (hβ : 0 < β) :
    (𝔼 x, normal A x) = 1 := by
  simp only [normal, div_eq_mul_inv, ← expect_mul]
  exact mul_inv_cancel₀ (hβ.trans_le h.2).ne'

theorem normal_nn (h : UnitWeight A β) (hβ : 0 < β) (x : F) : 0 ≤ normal A x :=
  div_nonneg (h.1 x).1 (hβ.trans_le h.2).le

theorem normal_le (h : UnitWeight A β) (hβ : 0 < β) (x : F) : normal A x ≤ 1/β :=
  (div_le_div_of_nonneg_right (h.1 x).2 (hβ.trans_le h.2).le).trans
    (one_div_le_one_div_of_le hβ h.2)

theorem weighted_law (h : UnitWeight A β) (hβ : 0 < β) : Law (weighted A) where
  nn z := div_nonneg (normal_nn h hβ _) (Nat.cast_nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simpa only [weighted, Fintype.sum_unique, ← sum_over, Fintype.expect_eq_sum_div_card,
      ZMod.card] using normal_avg h hβ

theorem weighted_slice (A : F → ℝ) (i : Unit) : sliceD (weighted A) i = normal A := by
  funext x
  exact mul_div_cancel₀ _ (NeZero.ne (p:ℝ))

theorem normal_l2 (h : UnitWeight A β) (hβ : 0 < β) :
    ∑ r, ‖fourier (normal A) r‖^2 ≤ 1/β := by
  unfold fourier
  rw [parseval]
  have ha (x : F) : ‖(normal A x:ℂ)‖^2 ≤ normal A x * (1/β) := by
    rw [Complex.norm_of_nonneg (normal_nn h hβ x), sq]
    exact mul_le_mul_of_nonneg_left (normal_le h hβ x) (normal_nn h hβ x)
  apply (expect_le_expect (s := univ) (fun x _ => ha x)).trans
  rw [← expect_mul, normal_avg h hβ, one_mul]

theorem normal_mass (ha : UnitWeight A β) (hb : UnitWeight B β) (hβ : 0 < β) :
    massFG (normal B) (normal A) ≤ 1/β := by
  apply le_of_sq_le_sq _ (by positivity)
  apply (sum_mul_sq_le_sq_mul_sq univ (fun r => ‖fourier (normal B) r‖)
    (fun r => ‖fourier (normal A) r‖)).trans
  rw [sq (1/β)]
  exact mul_le_mul (normal_l2 hb hβ) (normal_l2 ha hβ)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem weighted_cost (h : UnitWeight A β) (hβ : 0 < β) (hh : 2/β ≤ (2:ℝ)^H) :
    log (Fintype.card F) - condEntropy (weighted A) ≤ H := by
  have hl := weighted_law h hβ
  have hm (i : Unit) : marginal (weighted A) i = 1 := by
    simpa only [Fintype.sum_unique, show i = default from Subsingleton.elim _ _]
      using (marginal_law hl).total
  have hu : 1/β ≤ (2:ℝ)^H := (div_le_div_of_nonneg_right (by norm_num) hβ.le).trans hh
  have he (z : F × Unit) :
      atom (weighted A z) (flat (weighted A) z) ≤ weighted A z * (H:ℝ) := by
    rcases (hl.nn z).eq_or_lt with hz | hz
    · simp [← hz]
    have hn : 0 < normal A z.1 := by
      by_contra! hle
      exact hz.not_ge (div_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg _))
    rw [atom, flat, hm, ZMod.card, weighted, log_div hn.ne' (NeZero.ne (p:ℝ)),
      log_div one_ne_zero (NeZero.ne (p:ℝ)), log_one, sub_sub_sub_cancel_right, sub_zero]
    apply mul_le_mul_of_nonneg_left _ hz.le
    have hh' := Real.log_le_log hn ((normal_le h hβ z.1).trans hu)
    rw [log_pow] at hh'
    have ht : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact hh'.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ht)
  rw [← kl_flat hl]
  apply (sum_le_sum (s := univ) (fun z _ => he z)).trans
  rw [← sum_mul, hl.total, one_mul]

end Scales.Double.Entropy
