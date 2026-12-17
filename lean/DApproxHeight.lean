import DApproxScale

/-! Uniform lower bound for the lengths after composition. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

variable {C : ℕ} {R B M H : ℝ}

namespace Scale

variable (s : Scale C n R B M H)
include s

theorem base_case [NeZero N] [NeZero p]
    (hp : (p:ℝ) ≤ R*N) (h : 4*M*H^(n+1) ≤ log p) :
    log p / H^(n+1) ≤ log N := by
  have hH : 2 ≤ H^(n+1) :=
    (by linarith [s.height_big] : 2 ≤ H).trans
      (le_self_pow₀ (by linarith [s.height_big]) (by omega))
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have h₁ := log_le_log hp0 hp
  rw [log_mul s.ratio_pos.ne' hn.ne'] at h₁
  have h₂ : 4*M ≤ log p := le_trans (le_mul_of_one_le_right
    (by linarith [s.size_big]) (by linarith)) h
  have hm := s.size_big
  apply le_trans (div_le_div_of_nonneg_left (by linarith) (by norm_num) hH)
  linarith [s.size_ratio,log_le_sub_one_of_pos s.ratio_pos]

theorem height (h : 4*M*H^(n+1) ≤ log p) :
    4*M ≤ log p/H := by
  have hh := s.height_big
  rw [le_div_iff₀ (by linarith)]
  exact le_trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (by linarith : 1 ≤ H) (by omega : n+1 ≠ 0)) (by linarith [s.size_big])) h

theorem wide_box [NeZero W] (h : 4*M ≤ log W) : 100*exp M/tol R ≤ W ∧ 4*R ≤ (W:ℝ) := by
  have hα := s.tol_pos
  have hw : 0 < (W:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have ht := wide s.size_big hα s.tol_size
  exact ⟨(log_le_log_iff (by positivity) hw).mp (ht.trans h),
    by linarith [s.size_ratio,log_le_sub_one_of_pos hw]⟩

omit s in
theorem next_height (hs : Scale C (n+1) R B M H)
    (hp : 4*M*H^(n+1+1) ≤ log p) (hq : log p / H ≤ log q) :
    4*M*H^(n+1) ≤ log q ∧ log p/H^(n+1+1) ≤ log q/H^(n+1) := by
  have hh : 0 < H := by linarith [hs.height_big]
  constructor
  · apply le_trans _ hq
    rw [le_div_iff₀ hh,mul_assoc,← pow_succ]
    exact hp
  rw [pow_succ' H (n+1),← div_div]
  exact div_le_div_of_nonneg_right hq (by positivity)

end Scale
end Scales.Double.Approx
