import DInitialBase
import DScheduleStage

/-! Explicit numerical assumptions used to turn stages into a box. -/
noncomputable section
namespace Scales.Double.Initial
open Transfer Transport Delete Finset Real Schedule
open scoped Classical BigOperators

abbrev Row (n r k H : ℕ) := Position (Fin n) (Fin r) k H

def penalty (n j : ℕ) : ℝ := 2 * (factor n)^j

structure Bounds (n p r k H G : ℕ) (α B L Ltop D γ η X : ℝ) : Prop where
  rank : 1 ≤ r
  base : 1 ≤ B
  base_le : B ≤ L
  records : ((r * ell k H ^ n : ℕ) : ℝ) * (B+1) ≤ L
  eta : 0 < η
  eta_le : η ≤ 1
  loss : 0 ≤ γ
  chance : (1000 * n * (ell k H : ℝ)^4 / η)^n * (1/2)^H ≤ γ
  deletion : (2 * n * r : ℝ) / ((k:ℝ) + 1) ≤ α/8
  score : ((n:ℝ)+2) * penalty n (n+1) * γ ≤ α/4
  shrink : 2 ≤ D
  size : D^(n+4) ≤ log p
  width : D^(n+1) ≤ X
  tolerance : (r:ℝ)*(1+exp Ltop)^(n+1) ≤ exp D

def Stages (n p r k H G : ℕ) [NeZero p] (L Ltop D γ η : ℝ) : Prop :=
  ∀ d : Base n p k H (Row n r k H), d.b = Delete.cost r k → d.η = η →
    ∀ C : Menu (Fin n) (ZMod p), (∀ i, (C i).card ≤ n*G) →
      Stage (d.tasks C) G L Ltop D γ

end Scales.Double.Initial
