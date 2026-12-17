import DOrderStep
import Blocks

/-! Shared bounds for the approximation descent.
The child ratio and inverse error allowance are both RB. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

variable {C : ℕ} {R B M H : ℝ}

structure Scale (C n : ℕ) (R B M H : ℝ) : Prop where
  ratio : 1 ≤ R
  base : 100 ≤ B
  room : 16*((n:ℝ)+2) ≤ B
  pad : overhead n ≤ B
  budget : 16*(R*B^(n+1))^2 ≤ M
  cost : Scales.Double.Order.cost C n M ≤ H

def tol (R : ℝ) := 1/(16*R^2)

namespace Scale

variable (s : Scale C n R B M H)
include s

theorem base_one : 1 ≤ B := by linarith [s.base]

theorem ratio_pos : 0 < R := by linarith [s.ratio]

theorem size_ge :
    R*B^(n+1) ≤ M := by
  have h := one_le_mul_of_one_le_of_one_le s.ratio (one_le_pow₀ (n:=n+1) s.base_one)
  exact (le_self_pow₀ h (by decide : 2 ≠ 0)).trans
    ((le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 16)).trans s.budget)

theorem size_base : R*B ≤ M :=
  (mul_le_mul_of_nonneg_left (le_self_pow₀ s.base_one (by omega : n+1 ≠ 0))
    s.ratio_pos.le).trans s.size_ge

theorem size_big : 100 ≤ M := s.base.trans
  ((le_mul_of_one_le_left (zero_le_one.trans s.base_one) s.ratio).trans s.size_base)

theorem size_ratio : R ≤ M :=
  (le_mul_of_one_le_right s.ratio_pos.le s.base_one).trans s.size_base

theorem size_one : 1 ≤ M := by linarith [s.size_big]

theorem size_height : M ≤ H := (cost_lb C n s.size_one).trans s.cost

theorem height_big : 100 ≤ H := s.size_big.trans s.size_height

theorem tol_pos : 0 < tol R := by
  have := s.ratio_pos
  unfold tol
  positivity

theorem tol_small : tol R ≤ 1/4 := by
  exact one_div_le_one_div_of_le (by norm_num) (by
    linarith [one_le_pow₀ (n:=2) s.ratio])

theorem tol_size : 1/tol R ≤ M := by
  rw [tol,one_div,inv_div,div_one]
  apply le_trans _ s.budget
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ s.ratio_pos.le
  exact le_mul_of_one_le_right s.ratio_pos.le (one_le_pow₀ s.base_one)

theorem margin : 1/(2*R) + (2*R*tol R + 2*tol R) + tol R < 1/R := by
  have h := s.ratio_pos
  unfold tol
  field_simp
  linarith [s.ratio]

omit s in
theorem next (hs : Scale C (n+1) R B M H) : Scale C n (R*B) B M H := by
  refine ⟨one_le_mul_of_one_le_of_one_le hs.ratio hs.base_one,hs.base,?_,
    (overhead_mono (Nat.le_succ n)).trans hs.pad,?_,
    (cost_mono C hs.size_one (Nat.le_succ n)).trans hs.cost⟩
  · have h := hs.room
    push_cast at h
    linarith
  · rw [mul_assoc R,← pow_succ']
    exact hs.budget

end Scale
end Scales.Double.Approx
