import DEntPhase
import DDeleteRank

/-!
# Dissociated Riesz products

Their Fourier transform vanishes outside the signed span, and the
constant coefficient is one. We allow arbitrary phases.
-/

noncomputable section
namespace Scales.Double.Entropy
open Scales.Double.Delete Finset Scales.Upper.Fourier
open scoped ComplexConjugate

variable {p : ℕ} [NeZero p] {A B : Type} [Fintype A] [Fintype B]
local notation "F" => ZMod p
variable {μ : ZMod p × A → ℝ} {j : ℕ}

def wave (c : F → ℂ) (r x : F) := (c r * χ (r*x)).re

def riesz (c : F → ℂ) (s : Finset F) (x : F) :=
  ∏ r ∈ s, (1 + wave c r x / 4)

def moment (c : F → ℂ) (s : Finset F) (r : F) :=
  ∑ x, (riesz c s x : ℂ) * χ (r*x)

theorem moment_insert (c : F → ℂ) {s : Finset F} {a : F} (ha : a ∉ s) (r : F) :
    moment c (insert a s) r =
      moment c s r + c a / 8 * moment c s (r+a) + conj (c a) / 8 * moment c s (r-a) := by
  simp only [moment, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have he (z : ℂ) : (z.re : ℂ) = (z + conj z) / 2 := by
    rw [Complex.add_conj]
    push_cast
    ring
  have hq : riesz c (insert a s) x = (1 + wave c a x / 4) * riesz c s x := prod_insert ha
  simp only [hq, wave, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, he, map_mul,
    conj_χ, add_mul, sub_eq_add_neg, χ_add]
  ring

theorem moment_outside (c : F → ℂ) (s : Finset F) (r : F) (hr : ¬ SignedSpan s r) :
    moment c s r = 0 := by
  induction s using Finset.induction_on generalizing r with
  | empty =>
    have hn : r ≠ 0 := fun h => hr ⟨∅, by simp, ∅, by simp, by simp [h]⟩
    simp only [moment, riesz, prod_empty, Complex.ofReal_one, one_mul, mul_comm r]
    rw [orthogonality, ite_eq_right hn]
  | @insert a s ha ih =>
    have h₀ : ¬ SignedSpan s r := fun h => hr (h.mono (subset_insert _ _))
    have h₁ : ¬ SignedSpan s (r+a) := by
      rintro ⟨u, hu, v, hv, he⟩
      apply hr
      refine ⟨u, hu.trans (subset_insert _ _), insert a v, insert_subset_insert a hv, ?_⟩
      rw [sum_insert (fun h => ha (hv h))]
      calc
        r = (r+a) - a := by abel
        _ = _ := by rw [he]; abel
    have h₂ : ¬ SignedSpan s (r-a) := by
      rintro ⟨u, hu, v, hv, he⟩
      apply hr
      refine ⟨insert a u, insert_subset_insert a hu, v, hv.trans (subset_insert _ _), ?_⟩
      rw [sum_insert (fun h => ha (hu h))]
      calc
        r = (r-a) + a := by abel
        _ = _ := by rw [he]; abel
    rw [moment_insert c ha, ih r h₀, ih _ h₁, ih _ h₂]
    ring

theorem moment_zero (c : F → ℂ) (s : Finset F) (hs : Dissociated s) :
    moment c s 0 = p := by
  induction s using Finset.induction_on with
  | empty => simp [moment, riesz, ZMod.card]
  | @insert a s ha ih =>
    have hsub : s ⊆ insert a s := subset_insert _ _
    have hd : Dissociated s :=
      fun _ hu _ hv he => hs _ (hu.trans hsub) _ (hv.trans hsub) he
    have hn : ¬ SignedSpan s a := by
      rintro ⟨u, hu, v, hv, he⟩
      have heq : insert a v = u := hs _ (insert_subset_insert a hv) _ (hu.trans hsub) (by
        rw [sum_insert (fun h => ha (hv h)), ← eq_sub_iff_add_eq]
        exact he)
      exact ha (hu (heq ▸ mem_insert_self a v))
    have hn' : ¬ SignedSpan s (-a) := by
      rintro ⟨u, hu, v, hv, he⟩
      exact hn ⟨v, hv, u, hu, (neg_eq_iff_eq_neg.mp he).trans (neg_sub _ _)⟩
    rw [moment_insert c ha, ih hd, zero_add, zero_sub,
      moment_outside c _ _ hn, moment_outside c _ _ hn']
    ring

theorem riesz_sum (c : F → ℂ) (s : Finset F) (hs : Dissociated s) :
    ∑ x, riesz c s x = p := by
  apply Complex.ofReal_injective
  simpa [moment] using moment_zero c s hs

end Scales.Double.Entropy
