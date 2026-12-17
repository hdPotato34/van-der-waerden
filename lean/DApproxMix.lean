import DApproxPart
import DApproxGame

/-! Linear averaging over the root progression partition. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

variable (C : Cover N v V) {f g : Fin C.N → ℝ}

theorem combine_mono (h : ∀ i, f i ≤ g i) : combine C f ≤ combine C g :=
  expect_le_expect fun _ _ => h _

theorem combine_congr (h : ∀ i, f i = g i) : combine C f = combine C g :=
  congrArg (combine C) (funext h)

theorem combine_add (f g : Fin C.N → ℝ) :
    combine C (fun i => f i + g i) = combine C f + combine C g :=
  expect_add_distrib _ _ _

theorem combine_const [NeZero N] (c : ℝ) : combine C (fun _ => c) = c :=
  Fintype.expect_const _

theorem combine_mul (c : ℝ) (f : Fin C.N → ℝ) :
    combine C (fun i => c * f i) = c * combine C f :=
  (mul_expect _ _ _).symm

theorem combine_expect {I : Type} [Fintype I] (f : I → Fin C.N → ℝ) :
    (𝔼 y, combine C (f y)) = combine C (fun i => 𝔼 y, f y i) :=
  expect_comm _ _ _

theorem mean_glue (u : Utility Y) (a : ∀ i, Fin (C.len i) → Y) :
    u.mean (glue C a) = combine C (fun i => (u.sub (C.start i) v).mean (a i)) := by
  unfold Utility.mean
  rw [combine_eq C]
  apply combine_congr
  intro i
  apply expect_congr rfl
  intro j _
  rw [glue_apply]
  rfl

end Scales.Double.Approx
