import DEntWeight

/-!
# Approximation for bounded, biased inputs
-/

noncomputable section
namespace Scales.Double.Entropy
open Scales.Double.Delete Finset Scales.Upper.Fourier Real
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p]
local notation "F" => ZMod p
variable {A B : ZMod p → ℝ} {β : ℝ} {H : ℕ}

def chosen (B : F → ℝ) (m : ℕ) (δ : ℝ) : Finset F :=
  univ.filter fun r => 1/2 ≤ ‖mult (kernel (weighted B) m) r‖ ∧ δ ≤ ‖fourier (normal B) r‖

def trunc (A B : F → ℝ) (m n : ℕ) (δ : ℝ) :=
  cut (smooth (weighted B) m) (kernel (weighted B) m) n δ (normal B) (normal A)

theorem trunc_mem (A B : F → ℝ) (m n : ℕ) (δ : ℝ) (r : F) (h : trunc A B m n δ r ≠ 0) :
    r ∈ chosen B m δ := by
  rw [trunc, cut] at h
  exact mem_filter.mpr ⟨mem_univ _, of_not_not fun hn => h (ite_eq_right hn)⟩

theorem chosen_witness (hb : UnitWeight B β) (hβ : 0 < β) (m : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (r : F) (hr : r ∈ chosen B m δ) :
    β*δ ≤ ‖fourier B r‖ := by
  have hm := hβ.trans_le hb.2
  have he : fourier B r = ((𝔼 z, B z) : ℝ) * fourier (normal B) r := by
    simp only [fourier, coeff, mul_expect]
    apply expect_congr rfl
    intro x _
    rw [← mul_assoc, ← Complex.ofReal_mul, normal, mul_div_cancel₀ _ hm.ne']
  rw [he, norm_mul, Complex.norm_of_nonneg hm.le]
  exact mul_le_mul hb.2 (mem_filter.mp hr).2.2 hδ hm.le

theorem chosen_rank (hb : UnitWeight B β) (hβ : 0 < β) (hh : 2/β ≤ (2:ℝ)^H)
    (m : ℕ) (δ : ℝ) :
    (Delete.rank (chosen B m δ) : ℝ) ≤ 16*m*H := by
  have h := weighted_law hb hβ
  have hd := chang (kernel_law h m) (basis_spec (chosen B m δ)).2.1
    (fun _ hr => (mem_filter.mp ((basis_spec _).1 hr)).2.1)
  rw [Delete.rank, mul_assoc]
  exact hd.trans (mul_le_mul_of_nonneg_left ((kernel_kl h m).trans
    (mul_le_mul_of_nonneg_left (weighted_cost hb hβ hh) (Nat.cast_nonneg _))) (by norm_num))

theorem trunc_mass (ha : UnitWeight A β) (hb : UnitWeight B β) (hβ : 0 < β)
    {m : ℕ} (hm : 0 < m) (n : ℕ) (δ : ℝ) : ∑ r, ‖trunc A B m n δ r‖ ≤ 1/β :=
  (cut_le (smooth_law (weighted_law hb hβ) hm) _ n δ _ _).trans (normal_mass ha hb hβ)

theorem trunc_error (ha : UnitWeight A β) (hb : UnitWeight B β) (hβ : 0 < β)
    (hh : 2/β ≤ (2:ℝ)^H) {m : ℕ} (hm : 0 < m) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (𝔼 x, |biasedConv A B x - (series (trunc A B m n δ) x).re|) ≤
      n * (2 * √((H:ℝ)/(2*m))) + ((1/2:ℝ)^n * (1/β) + δ*(1/β)) := by
  have hl := weighted_law hb hβ
  have hr := weighted_law ha hβ
  let P := joint (weighted B) (weighted A)
  let K := smooth (weighted B) m
  let t := array (iterateConv K P n) () ()
  have htv := (canonical_tv hl hr hm).trans
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (weighted_cost ha hβ hh) (by positivity)))
  have h₁ : (𝔼 x, |biasedConv A B x - t x|) ≤ n * (2 * √((H:ℝ)/(2*m))) := by
    have hi := iterate_l1 (smooth_law hl hm) P n
    rw [← array_l1] at hi
    have he : array P () () = biasedConv A B := by
      rw [show P = joint (weighted B) (weighted A) from rfl, array_prod, weighted_slice,
        weighted_slice]
      rfl
    simp only [Fintype.sum_unique, show (default : Unit) = () from rfl, he] at hi
    apply hi.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold P
    unfold tv at htv
    linarith
  have ht (r : F) : fourier t r = raw K n (normal B) (normal A) r := by
    unfold t P
    rw [fourier_iterate, weighted_slice, weighted_slice]
    rfl
  have hu : β ≤ 1 := ha.2.trans (expect_le univ_nonempty (fun x _ => (ha.1 x).2))
  have hc : 1/β ≤ (1/β)^2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div hβ).mpr hu)
  have h₂ := cut_error (smooth_law hl hm) (smooth_mult hl hm) n hδ (normal B) (normal A)
    t ht (show 0 ≤ 1/β by positivity) ((normal_l2 ha hβ).trans hc)
  apply le_trans _ (add_le_add h₁
    (h₂.trans (add_le_add (mul_le_mul_of_nonneg_left (normal_mass ha hb hβ)
      (by positivity)) le_rfl)))
  rw [← expect_add_distrib]
  exact expect_le_expect fun x _ => abs_sub_le _ _ _

end Scales.Double.Entropy
