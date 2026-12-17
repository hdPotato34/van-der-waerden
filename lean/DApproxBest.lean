import DApproxBlock
import DApproxMix

/-! A choice of a child partition can be made independently of both
frozen parameters, by maximizing over a finite family of witnesses. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

namespace Game

variable [NeZero p] (G : Game p n A Y) (u : Utility Y)

def Result (N : ℕ) (L δ : ℝ) :=
  ∃ a : Fin N → Y, Partitioned N L a ∧ G.score u N ≤ G.mass * u.mean a + δ

variable (D : Game p (n+1) A Y) (o : Fin n → ZMod p)
  {m : ℕ} [NeZero W] [NeZero q] {L δ δ' : ℝ} (r : ℕ)

theorem best (hm : m ≤ W) (hq : (n+1)*W ≤ q) (hd : δ ≤ ((W:ℝ)/q)^n * δ')
    (h : ∀ z t, (D.child o v W q r z t).Result (u.sub r v) m L δ) :
    ∃ a : Fin m → Y, Partitioned m L a ∧
      ∀ z t, D.block u o v W r z t m ≤ D.coeff o v W t * (u.sub r v).mean a + δ' := by
  unfold Result at h
  choose a ha hb using h
  obtain ⟨⟨z₀,t₀⟩,_,hmax⟩ := exists_max_image (univ : Finset (F × F))
    (fun x => (u.sub r v).mean (a x.1 x.2)) univ_nonempty
  refine ⟨a z₀ t₀,ha _ _,fun z t => ?_⟩
  have h' := (hb z t).trans (add_le_add le_rfl hd)
  rw [child_score _ _ _ _ _ _ _ _ _ hm hq,child_mass _ _ _ _ _ _ _ _ hq,
    mul_assoc,← mul_add] at h'
  have hp : 0 < ((W:ℝ)/q)^n :=
    pow_pos (div_pos (Nat.cast_pos.mpr (NeZero.pos _)) (Nat.cast_pos.mpr (NeZero.pos _))) _
  exact (le_of_mul_le_mul_left h' hp).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hmax (z,t) (mem_univ _)) (D.coeff_nonneg o v W t)) le_rfl)

end Game
end Scales.Double.Approx
