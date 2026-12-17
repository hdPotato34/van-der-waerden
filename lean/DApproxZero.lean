import DApproxBest

/-! With no shifts the root output is constant. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

namespace Game

variable (G : Game p 0 A Y) (u : Utility Y)

theorem output_zero (x : F) (h : Fin 0 → F) :
    G.output x h = G.decode (fun ω => G.P.phi ω 0) (fun ω => G.P.psi ω 0) := by
  unfold output
  congr 1
  · funext ω
    rw [Subsingleton.elim ω (origin 0),G.P.phi0]

theorem zero [NeZero p] [NeZero N] {L δ : ℝ} (hl : L ≤ log N) (hd : 0 ≤ δ) :
    G.Result u N L δ := by
  let y := G.decode (fun ω => G.P.phi ω 0) (fun ω => G.P.psi ω 0)
  refine ⟨fun _ => y,Partitioned.const (NeZero.pos _) hl y,?_⟩
  apply le_add_of_le_of_nonneg _ hd
  exact le_of_eq (by simp only [score,eval,output_zero,← mul_expect,← expect_mul,
    mass,Utility.mean,y])

end Game
end Scales.Double.Approx
