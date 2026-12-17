import DApproxHeight
import DApproxSelect

/-! Calling the single-box spectral input with the centered row. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

variable {C : ℕ} {R B M H : ℝ}

namespace Game
variable [Fact p.Prime] [Fintype A] [NeZero N] (G : Game p (n+1) A Y) (u : Utility Y)

theorem choose_box (hs : Spectral C) (s : Scale C (n+1) R B M H)
    (hc : log (Fintype.card A) ≤ R) (hp : 4*M*H^(n+1+1) ≤ log p)
    {O : ℝ} (ho : 0 ≤ O) (ho' : O ≤ 1)
    (he : G.score u N - G.mass * O = 1/R) :
    ∃ (o : Fin n → F) (v W : ℕ) (_ : NeZero W),
      0 < v ∧ v*W ≤ p ∧ log p/H ≤ log W ∧ G.wins (R:=R) u N M (tol R) O o v W := by
  have hH := (s.next).cost
  have h₀ := s.height_big
  have hm := s.size_big
  have hw := s.height hp
  have hph : H ≤ log p := le_trans
    (le_mul_of_one_le_left (by linarith) (by linarith)) ((le_div_iff₀ (by linarith)).mp hw)
  have hcard := log_alphabet n s.base s.ratio (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.base_one (Nat.le_succ (n+1))) s.ratio_pos.le |>.trans s.size_ge) hc
  obtain ⟨o,v,W,hw',hv,hvp,hl,h⟩ := hs p n A G.P M (tol R) (by linarith)
    s.tol_pos s.tol_small s.tol_size hcard (hH.trans hph) (G.rowTest u N O)
    (G.test_bound u ho ho')
  rw [test_mean,he] at h
  refine ⟨o,v,W,hw',hv,hvp,?_,h⟩
  exact le_trans (div_le_div_of_nonneg_left (by linarith)
    (lt_of_lt_of_le (by linarith : 0 < M) (cost_lb C n s.size_one)) hH) hl

end Game
end Scales.Double.Approx
