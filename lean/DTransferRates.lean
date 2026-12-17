import DTransportPropagation

/-! Explicit scalar hypotheses for a single reduction of arity. -/

noncomputable section
namespace Scales.Double.Transfer
open Transport Real

def sigma (n : ℕ) (L : ℝ) := exp (-(2:ℝ)^n * (L+1))
def toler (Q : ℕ) (γ : ℝ) := γ/(100*Q)
def commonMin (n Q : ℕ) (γ L : ℝ) := toler Q γ * sigma n L ^ 3 / 128
def seedLog (n : ℕ) (L : ℝ) := log (4/sigma n L)

/-- The same front end serves positive arity and the terminal constant case. -/
structure Front {n p : ℕ} (C₀ : Menu (Fin n) (ZMod p)) (k H Q J m : ℕ)
    (L Qstar γ η : ℝ) : Prop where
  L_min : 2 ≤ L
  gamma_le : γ ≤ 1/4
  rates : Rates C₀ k H Q J m (seedLog n L) Qstar γ η

/-- W is the reference width, U the actual output width. M counts paired
translations, K counts anchor samples. B is Transport.budget ρ J B₀ L. -/
structure Reduction (n Q W U M K : ℕ) (L B γ β L' : ℝ) : Prop where
  width : U^2 ≤ W
  tail : n*(U:ℝ) ≤ γ*W
  error : 2*exp B ≤ W
  beta_pos : 0 < β
  samples : 2*Q ≤ γ*β*commonMin n Q γ L*M
  anchors : Q*exp B*M*4^n*2*n ≤ γ*K
  nodes : 4*n*L ≤ L'
  rows : B + log (4*n) ≤ L'
  choices : exp B*M*4^n*(K:ℝ)^(2*n) ≤ exp L'

/-- No reference patches are needed when all active supports are empty. -/
structure Constants (n Q ρ N U : ℕ) (B γ : ℝ) : Prop where
  step : U^(8*Q*ρ+1) ≤ N
  tail : n*(U:ℝ)^(8*Q*ρ+1) ≤ γ*N
  error : exp B*(1/(U:ℝ)^8 + (U:ℝ)^(8*Q*ρ)/(N:ℝ)^4) ≤ 1/(U:ℝ)^4

end Scales.Double.Transfer
