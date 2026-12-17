import PrimePartition
import CubeDefs

/-! Averaging mixed cubes. The induction only needs the mean of the
input functions, and the partition is free to depend on that mean. -/
noncomputable section
namespace Scales.Upper.CubeApprox
open Finset Real IntervalStep Completion PrimePartition
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

/-- A labelled partition of the prime cycle into ordinary progressions,
with a bound on its number of labels. Empty labels are allowed. -/
structure Model (p : ℕ) [Fact p.Prime] (H : ℝ) where
  m : ℕ
  label : ZMod p → Fin m
  value : Fin m → ℂ
  ordinary : ∀ a, Ordinary (restrictCell p (cell label a))
  count : (m : ℝ) * exp (log p / H) ≤ p

def Model.eval {H : ℝ} (P : Model p H) (x : ZMod p) := P.value (P.label x)

def Fits (H ε : ℝ) (V : ZMod p → ℂ) :=
  ∃ P : Model p H, (𝔼 x, ‖V x - P.eval x‖) ≤ ε

omit [Fact p.Prime] in
theorem count_mono {H H' m : ℝ} (hm : 0 ≤ m) (hH : 0 < H) (hle : H ≤ H')
    (h : m * exp (log p / H) ≤ p) : m * exp (log p / H') ≤ p :=
  le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (div_le_div_of_nonneg_left (log_natCast_nonneg p) hH hle)) hm) h

def base (s U : ℕ) (ε : ℝ) : ℝ := (8*(s:ℝ))^s * 2 * U / ε

def bound (C s U : ℕ) (ε : ℝ) : ℝ := base s U ε ^ exponent C (s+1)

def Stage (C s : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] [Nonempty I] (ε : ℝ),
    0 < ε → ε ≤ 1 → bound C s (Fintype.card I) ε ≤ log p →
    ∀ f : I → (Fin s → Bool) → ZMod p → ℂ, (∀ i ω x, ‖f i ω x‖ ≤ 1) →
      Fits (bound C s (Fintype.card I) ε) ε (fun x => 𝔼 i, CubeDefs.mixed (f i) x)

def AllStages (C : ℕ) := ∀ s, 2 ≤ s → Stage C s

theorem base_ge {s U : ℕ} {ε : ℝ} (hs : 2 ≤ s) (hu : 0 < U) (he : 0 < ε)
    (he' : ε ≤ 1) : 2 ≤ base s U ε := by
  have h : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hi : (1:ℝ) ≤ U := by exact_mod_cast hu
  have h1 := one_le_pow₀ (show (1:ℝ) ≤ 8*s by linarith) (n:=s)
  rw [base, le_div_iff₀ he]
  nlinarith

theorem bound_ge (C : ℕ) {s U : ℕ} {ε : ℝ} (hs : 2 ≤ s) (hu : 0 < U) (he : 0 < ε)
    (he' : ε ≤ 1) : 1 ≤ bound C s U ε :=
  one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans (base_ge hs hu he he'))

end Scales.Upper.CubeApprox
