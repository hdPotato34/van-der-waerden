import LBase

/-! The positive Hankel measurements on the padded torus. -/
noncomputable section
namespace Scales.Convolution.Hankel
open Finset
open scoped Classical

abbrev Grid (n D : ℕ) := Fin n → Fin D
abbrev Ambient (n N : ℕ) := Fin n → ZMod N

def weight (D j : ℕ) {n : ℕ} (v : Fin n) : ℕ :=
  if v.val < j then D ^ v.val else 1

def node (D B j G : ℕ) {n : ℕ} (v : Fin n) (r : Fin D) : ℕ :=
  B ^ (G * weight D j v) + r.val

def kernel (n N D B j G h : ℕ) (p : Ambient n N) : ℤ :=
  if ∀ v, (p v).val < 3 * D then
    (B : ℤ) ^ (G*h*D^j) *
      ∑ ρ : Grid n D, ∏ v, (node D B j G v (ρ v) : ℤ) ^ (3*D - 1 - (p v).val)
  else 0

def Detect : Prop :=
  ∀ {n N D B r T : ℕ} [NeZero N] (_hn : 0 < n) (_hd : 2 ≤ D)
    (_hN : 5*D ≤ N) (_hb : (2*n*D^n+2)^8 ≤ B) (_hT : r ≤ 2^T) (_hD : D ≤ 2^T)
    (z : Ambient n N → ℝ)
    (_hs : ∀ x, ¬ (∀ v, (x v).val < D) → z x = 0)
    (_hu : ∀ x, |z x| * (B:ℝ)^(100*n*D) ≤ 1)
    (_hl : ∃ x, 1 ≤ |z x| * (B:ℝ)^(3*r*D^n)),
    ∃ j ∈ Icc 1 n, ∃ g ≤ T, ∃ h ≤ 300*n, ∃ x : Ambient n N,
      let F := quad (kernel n N D B j (2^g) h) z x
      1 ≤ F * (B:ℝ)^(3*(2^g)) ∧ F * (B:ℝ)^2 ≤ 2 ∧ (2^g ≤ D ∨ 2^g ≤ r)

def Support : Prop :=
  ∀ {n N D B j G h : ℕ} [NeZero N] (_hN : 5*D ≤ N)
    (z : Ambient n N → ℝ)
    (_hs : ∀ x, ¬ (∀ v, (x v).val < D) → z x = 0)
    (x : Ambient n N), ¬ (∀ v, (x v).val < 5*D) →
      quad (kernel n N D B j G h) z x = 0

end Scales.Convolution.Hankel
