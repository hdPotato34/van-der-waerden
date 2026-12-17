import DApproxScale

/-! Ordinary root partition and padding overhead. -/
noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

variable {C : ℕ} {R B M H : ℝ}

theorem root_cover (hR : 1 ≤ R) (hp : (p:ℝ) ≤ R*N)
    (hv : 0 < v) (hvp : v*W ≤ p) (hW : 4*R ≤ W) :
    ∃ V : ℕ, 0 < V ∧ 2*V ≤ W ∧ (W:ℝ) ≤ 4*R*V ∧ Nonempty (Cover N v V) := by
  let K := max 2 ⌈R⌉₊
  have hk : 2 ≤ K := le_max_left _ _
  have hr : R ≤ K := (Nat.le_ceil R).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hK : (K:ℝ) ≤ 2*R := by
    unfold K
    rw [Nat.cast_max,Nat.cast_ofNat]
    exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hR)])
  have hk0 : 0 < K := by omega
  let V := W/K
  have hV : 0 < V := Nat.div_pos (Nat.cast_le (α:=ℝ) |>.mp (by linarith)) hk0
  have hlow : K*V ≤ W := Nat.mul_div_le _ _
  have hhigh : W ≤ (2*K)*V := by
    have hlt : W < (V+1)*K := (Nat.div_lt_iff_lt_mul hk0).mp (Nat.lt_succ_self _)
    rw [mul_comm (V+1)] at hlt
    calc
      _ ≤ K*(V+1) := hlt.le
      _ ≤ K*(2*V) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hfit : v*V ≤ N := by
    have h : K*(v*V) ≤ p := by
      rw [mul_left_comm]
      exact (Nat.mul_le_mul_left _ hlow).trans hvp
    have h' : (K:ℝ)*(v*V:ℕ) ≤ (p:ℝ) := by exact_mod_cast h
    have hh := h'.trans (hp.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)))
    exact Nat.cast_le (α:=ℝ) |>.mp (le_of_mul_le_mul_left hh (Nat.cast_pos.mpr hk0))
  refine ⟨V,hV,(Nat.mul_le_mul_right _ hk).trans hlow,?_,exists_cover hv hV hfit⟩
  have h : (W:ℝ) ≤ 2*K*V := by exact_mod_cast hhigh
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

namespace Scale

variable (s : Scale C (n+1) R B M H)
include s

theorem next_ratio (hq : q < 4*((n+1)*W)) (hW : (W:ℝ) ≤ 4*R*V)
    {m : ℕ} (hm : V ≤ m) : (q:ℝ) ≤ (R*B)*m := by
  have hr := s.room
  push_cast at hr
  have h₁ : 16*((n:ℝ)+1) ≤ B := by linarith
  have h₂ : (q:ℝ) ≤ 4*((n:ℝ)+1)*W := by
    rw [mul_assoc]
    exact_mod_cast hq.le
  have h₃ := s.ratio_pos
  have h₄ := s.base
  calc
    _ ≤ 4*((n:ℝ)+1)*(4*R*V) := h₂.trans (mul_le_mul_of_nonneg_left hW (by positivity))
    _ = R*(16*((n:ℝ)+1))*V := by ring
    _ ≤ _ := by gcongr

theorem next_error [NeZero q] [NeZero W] (hq : q < 4*((n+1)*W)) :
    1/(R*B) ≤ ((W:ℝ)/q)^n * (1/(2*R)) := by
  have hr := s.ratio_pos
  have hq' : (q:ℝ) ≤ 4*((n:ℝ)+1)*W := by
    rw [mul_assoc]
    exact_mod_cast hq.le
  have ht : 1/(4*((n:ℝ)+1)) ≤ (W:ℝ)/q := by
    rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (NeZero.pos _)),one_mul,mul_comm]
    exact hq'
  have ha := (overhead_mono (Nat.le_succ n)).trans s.pad
  have h₁ : 1 ≤ 4*((n:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h₂ : 2*(4*((n:ℝ)+1))^n ≤ B := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h₁ (Nat.le_succ n)) (by norm_num : (0:ℝ) ≤ 2)).trans ha
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht n)
    (by positivity : 0 ≤ 1/(2*R)))
  apply le_trans (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h₂ hr.le))
  rw [div_pow,one_pow]
  exact le_of_eq (by field_simp)

end Scale
end Scales.Double.Approx
