import DEntBiasedApprox
import DEntBohr

/-!
# Biased convolution almost periods, with left-prescribed witnesses
-/

noncomputable section
namespace Scales.Double.Entropy
open Scales.Double.Delete Finset Scales.Upper.Fourier Real
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p]
local notation "F" => ZMod p
variable {A B : ZMod p → ℝ} {β : ℝ} {H : ℕ}

def biasDepth (H : ℕ) := 8*H + 100

def biasProbes (H : ℕ) := 2^100 * H * (biasDepth H)^2

theorem bias_card (hH : 1 ≤ H) :
    16 * biasProbes H * H ≤ 2^118 * H^4 := by
  have he : biasDepth H ≤ 128 * H := by unfold biasDepth; omega
  unfold biasProbes
  calc
    _ ≤ 16 * (2^100 * H * (128*H)^2) * H :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left he 2)))
    _ = _ := by ring

theorem bias_error (hβ : 0 < β) (hH : 1 ≤ H) (hh : 2/β ≤ (2:ℝ)^H) :
    (biasDepth H:ℝ) * (2 * √((H:ℝ)/(2*biasProbes H))) +
      ((1/2:ℝ)^biasDepth H * (1/β) + (1/2:ℝ)^biasDepth H * (1/β)) +
      8*(1/2:ℝ)^biasDepth H*(1/β) ≤ 1/(2:ℝ)^45 := by
  have h₁ : (biasDepth H:ℝ) * (2 * √((H:ℝ)/(2*biasProbes H))) ≤ 1/(2:ℝ)^49 := by
    have hd : 0 < biasDepth H := by unfold biasDepth; omega
    have hH' : 0 < H := hH
    have hm : (0:ℝ) < biasProbes H := by unfold biasProbes; positivity
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc,
      ← mul_div_assoc, div_le_iff₀ (by positivity)]
    unfold biasProbes
    push_cast
    nlinarith [show 0 ≤ (H:ℝ)*(biasDepth H:ℝ)^2 by positivity]
  have h₂ : (1/2:ℝ)^biasDepth H * (1/β) ≤ 1/(2:ℝ)^100 := by
    rw [one_div_pow, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity),
      mul_comm (1/(2:ℝ)^100), mul_one_div]
    have hh' := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
      (show H+100 ≤ biasDepth H by unfold biasDepth; omega)
    rw [pow_add] at hh'
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right (show (1:ℝ) ≤ 2 by norm_num) hβ.le).trans hh)
      (by positivity)).trans hh'
  linarith

private theorem phase_scale {c : F → ℂ} {s : Finset F} {n : ℕ} {d : F}
    (hβ : 0 < β) (h : ∀ r ∈ s, ‖χ (r*d) - 1‖ ≤ 8 / ((2:ℝ)^n * (1+s.card)))
    (hs : ∀ r, c r ≠ 0 → SignedSpan s r) (hc : ∑ r, ‖c r‖ ≤ 1/β) (x : F) :
    |(series c (x+d)).re - (series c x).re| ≤ 16*(1/2:ℝ)^n*(1/β) := by
  apply (shift_series (by positivity) h hs x).trans
  rw [mul_comm (16*((1/2:ℝ)^n))]
  apply mul_le_mul hc _ (by positivity) (by positivity)
  rw [one_div_pow, ← mul_div_assoc, mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show 0 < (2:ℝ)^n by positivity]

set_option maxRecDepth 4096 in
/-- The almost-period lemma of the guards argument. Only the second
input supplies the frequencies. -/
theorem biased (ha : UnitWeight A β) (hb : UnitWeight B β) (hβ : 0 < β)
    (hH : 1 ≤ H) (hh : 2/β ≤ (2:ℝ)^H) :
    ∃ Λ : Finset F, Λ.card ≤ 2^118 * H^4 ∧
      (∀ r ∈ Λ, β/(2:ℝ)^(8*H+100) ≤ ‖coeff (fun x => (B x : ℂ)) r‖) ∧
      ∀ d, (∀ r ∈ Λ, ‖χ (r*d) - 1‖ ≤ 8 / ((2:ℝ)^(8*H+100) * (1+Λ.card))) →
        (𝔼 x, |biasedConv A B (x+d) - biasedConv A B x|) / 2 ≤ 1 / (2:ℝ)^45 := by
  let m := biasProbes H
  let n := biasDepth H
  let δ := (1/2:ℝ)^n
  have hd : 0 < δ := by unfold δ; positivity
  have hm : 0 < m := by
    have hn : 0 < biasDepth H := by unfold biasDepth; omega
    have hH' : 0 < H := hH
    unfold m biasProbes
    positivity
  let s := chosen B m δ
  let Λ := basis s
  refine ⟨Λ, ?_, ?_, ?_⟩
  · have hc : Delete.rank s ≤ 16*m*H := by
      exact_mod_cast chosen_rank hb hβ hh m δ
    exact hc.trans (bias_card hH)
  · intro r hr
    have ht := chosen_witness hb hβ m hd.le r ((basis_spec s).1 hr)
    rw [show δ = 1/(2:ℝ)^(8*H+100) from one_div_pow _ _, mul_one_div] at ht
    exact ht
  intro d h
  let c := trunc A B m n δ
  have hs (r : F) (hr : c r ≠ 0) : SignedSpan Λ r :=
    basis_spans s (trunc_mem _ _ _ _ _ r hr)
  have hphase (x : F) : |(series c (x+d)).re - (series c x).re| ≤ 16*δ*(1/β) :=
    phase_scale hβ h hs (trunc_mass ha hb hβ hm n δ) x
  apply (shift_l1 (g := fun x => (series c x).re) (trunc_error ha hb hβ hh hm n hd.le)
    hphase).trans
  rw [show 16*δ*(1/β)/2 = 8*δ*(1/β) by ring]
  exact bias_error hβ hH hh

#print axioms biased

end Scales.Double.Entropy
