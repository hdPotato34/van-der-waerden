import DApproxBest
import DApproxFreeze

/-! Averaging frozen parameters after choosing one partition per
root part restores the same pure shift weight for every part. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

namespace Game

variable [Fact p.Prime] [NeZero W] [NeZero N]
  (G : Game p (n+1) A Y) (u : Utility Y)
  (C : Cover N v V) (o : Fin n → ZMod p)

def boxMass (v W : ℕ) [NeZero W] := 𝔼 t, G.coeff o v W t

theorem mass_swap :
    (𝔼 i : Fin n → ZMod W, G.weightRow (point o v i)) = G.boxMass o v W :=
  expect_comm _ _ _

omit [NeZero N] in
theorem frozen_swap :
    (𝔼 i : Fin n → ZMod W, G.frozen u C (point o v i)) =
      combine C (fun k => 𝔼 l : Fin (C.len k), 𝔼 t,
        G.block u o v W (C.start k) ((C.start k+v*l.val:ℕ):F) t (C.len k)) := by
  unfold frozen pair
  rw [combine_expect]
  apply combine_congr
  intro k
  rw [expect_comm]
  apply expect_congr rfl
  intro l _
  unfold block
  conv_rhs => rw [expect_comm]
  apply expect_congr rfl
  intro i _
  rw [expect_comm]
  exact expect_congr rfl fun t _ => expect_congr rfl fun j _ => rfl

theorem frozen_upper [NeZero q] {L δ δ' : ℝ} (hv : 0 < v) (hV : 0 < V)
    (hW : 2*V ≤ W) (hq : (n+1)*W ≤ q) (hd : δ ≤ ((W:ℝ)/q)^n * δ')
    (h : ∀ k z t, (G.child o v W q (C.start k) z t).Result
      (u.sub (C.start k) v) (C.len k) L δ) :
    ∃ a : Fin N → Y, Partitioned N L a ∧
      (𝔼 i : Fin n → ZMod W, G.frozen u C (point o v i)) ≤
        G.boxMass o v W * u.mean a + δ' := by
  choose a ha hb using fun k => best u G o _ ((C.hi k).le.trans hW) hq hd (h k)
  refine ⟨glue C a,partitioned_glue C hv a ha,?_⟩
  rw [frozen_swap,mean_glue,← combine_mul,← combine_const C δ',← combine_add]
  apply combine_mono
  intro k
  have : NeZero (C.len k) := ⟨(hV.trans_le (C.lo k)).ne'⟩
  apply expect_le univ_nonempty
  intro l _
  apply (expect_le_expect (s:=univ) (fun t _ =>
    hb k ((C.start k+v*l.val:ℕ):F) t)).trans_eq
  rw [expect_add_distrib,Fintype.expect_const,← expect_mul]
  rfl

end Game
end Scales.Double.Approx
