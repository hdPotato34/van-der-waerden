import DStatement
import DGeneral

/-! The unconditional common partition theorem and uniformity norm
corollary. DStatement supplies both arithmetic progression conclusions. -/
namespace Scales.Double
open Scales.Upper Finset Real
open scoped BigOperators ComplexConjugate

variable {p s a R : ℕ} [Fact p.Prime] {M K ε : ℝ}
local notation "F" => ZMod p

theorem common_approximation {U : Type} [AddCommGroup U] [Fintype U]
    {B : Fin s → Type} [∀ i, Fintype (B i)]
    (hs : 1 ≤ s) (ha : 1 ≤ a) (hm : 1 ≤ M) (he : 0 < ε) (he' : ε ≤ 1/2)
    (Y : ∀ i, F → U → B i) (v : Fin s → F → U)
    (hy : ∀ i x u z, Y i (x+z) (u+v i z) = Y i x u)
    (hb : ∑ i, log (Fintype.card (B i)) ≤ M)
    (T : (∀ i, B i) → Fin a → ℝ) (hT : ∀ w j, 0 ≤ T w j ∧ T w j ≤ 1)
    (hp : ((2+M+a)/ε)^((s+2)^82 : ℕ) ≤ log p) :
    ∃ f : Fin p → Fin a → ℝ, (∀ x j, 0 ≤ f x j ∧ f x j ≤ 1) ∧
      Approx.Ordinary p ((p:ℝ)^(1 / ((2+M+a)/ε)^((s+2)^82 : ℕ))) f ∧
      (𝔼 x : Fin p, ‖(fun j => 𝔼 u, T (fun i => Y i x.val u) j) - f x‖) ≤ ε :=
  Approx.common spectral hs ha hm he he' Y v hy hb T hT hp

theorem uniformity_tests (hs : 2 ≤ s) (hr : 1 ≤ R)
    (hk : 1 ≤ K) (he : 0 < ε) (he' : ε ≤ 1/2)
    (D : Fin R → F → ℂ) (hb : ∀ j x, ‖D j x‖ ≤ 1)
    (ht : ∀ j, ∀ g : F → ℂ, ‖𝔼 x, g x * conj (D j x)‖ ≤ K * Progression.gowers s g)
    (hp : ((R:ℝ)*(2*K/ε)^(2^s:ℕ))^((s+2)^85 : ℕ) ≤ log p) :
    ∃ f : Fin p → Fin R → ℂ, (∀ x j, ‖f x j‖ ≤ 1) ∧
      Approx.Ordinary p ((p:ℝ)^(1/((R:ℝ)*(2*K/ε)^(2^s:ℕ))^((s+2)^85 : ℕ))) f ∧
      ∀ j, (𝔼 x : Fin p, ‖D j (x.val:F) - f x j‖) ≤ ε :=
  General.dual spectral hs hr hk he he' D (fun j => ⟨hb j, ht j⟩) hp

#print axioms common_approximation
#print axioms uniformity_tests
end Scales.Double
