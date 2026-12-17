import DApproxScale

/-! Explicit choice of all parameters in terms of one base X.
The extra power for R also incorporates the grid alphabet. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

variable {C : ℕ} {R B M H : ℝ}

namespace Numerics

def ratio (n : ℕ) (X : ℝ) := X^((n+2)^3)
def base (n : ℕ) (X : ℝ) := X^((n+2)^6)
def budget (n : ℕ) (X : ℝ) := X^((n+2)^11)
def height (C n : ℕ) (X : ℝ) := cost C n (budget n X)
def exponent (C n : ℕ) := (n+2)^(C+16)

variable {X : ℝ}

theorem linear (n : ℕ) (hx : 2 ≤ X) : (n:ℝ)+1 ≤ X^n := by
  have h : n+1 ≤ 2^n := Nat.lt_two_pow_self
  exact (by exact_mod_cast h : (n:ℝ)+1 ≤ 2^n).trans (pow_le_pow_left₀ (by norm_num) hx _)

theorem base_room (n : ℕ) (hx : 2 ≤ X) :
    16*((n:ℝ)+2) ≤ base n X := by
  have h₁ : 16 ≤ X^4 := (by norm_num : (16:ℝ) ≤ 2^4).trans
    (pow_le_pow_left₀ (by norm_num) hx _)
  have h₂ : (n:ℝ)+2 ≤ X^(n+1) := by
    have h := linear (n+1) hx
    rw [Nat.cast_succ] at h
    linarith
  apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans
  rw [← pow_add]
  unfold base
  exact pow_le_pow_right₀ (by linarith) (by ring_nf; omega)

theorem base_pad (n : ℕ) (hx : 2 ≤ X) : overhead n ≤ base n X := by
  have h₁ : 4 ≤ X^2 := (by norm_num : (4:ℝ) ≤ 2^2).trans
    (pow_le_pow_left₀ (by norm_num) hx _)
  have h₂ := mul_le_mul h₁ (linear n hx) (by positivity) (by positivity)
  unfold overhead base
  apply (mul_le_mul hx (pow_le_pow_left₀ (by positivity) h₂ (n+1)) (by positivity)
    (by linarith)).trans
  rw [← pow_add,← pow_mul,← pow_succ']
  exact pow_le_pow_right₀ (by linarith) (by ring_nf; omega)

theorem budget_ge (n : ℕ) (hx : 2 ≤ X) :
    16*(ratio n X * base n X^(n+1))^2 ≤ budget n X := by
  have h₁ : 16 ≤ X^4 := (by norm_num : (16:ℝ) ≤ 2^4).trans
    (pow_le_pow_left₀ (by norm_num) hx _)
  apply (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans
  unfold ratio base budget
  rw [← pow_mul,← pow_add,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by linarith) (by ring_nf; omega)

theorem scale (C n : ℕ) (hx : 2 ≤ X) :
    Scale C n (ratio n X) (base n X) (budget n X) (height C n X) := by
  refine ⟨one_le_pow₀ (by linarith),?_,base_room n hx,base_pad n hx,budget_ge n hx,le_rfl⟩
  exact (by norm_num : (100:ℝ) ≤ 2^7).trans
    ((pow_le_pow_left₀ (by norm_num) hx _).trans
      (pow_le_pow_right₀ (by linarith) ((by decide : 7 ≤ 2^6).trans
        (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) _))))

theorem exponent_room (C n : ℕ) :
    2 + (n+2)^11 + ((n+2)^11*(n+2)^C)*(n+1) ≤ exponent C n := by
  unfold exponent
  rw [pow_add]
  have h : 1 ≤ (n+2)^C := Nat.one_le_pow C _ (by omega)
  calc
    _ ≤ (2+(n+2)^11)*(n+2)^C + ((n+2)^11*(n+2)^C)*(n+1) :=
      Nat.add_le_add_right (Nat.le_mul_of_pos_right _ h) _
    _ = (n+2)^C * (2+(n+2)^11+(n+2)^11*(n+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by ring_nf; omega)

theorem size (C n : ℕ) (hx : 2 ≤ X) :
    4*budget n X*height C n X^(n+1) ≤ X^exponent C n := by
  have h : 4 ≤ X^2 := (by norm_num : (4:ℝ) ≤ 2^2).trans
    (pow_le_pow_left₀ (by norm_num) hx _)
  have hn : 0 ≤ X := by linarith
  unfold height cost budget
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (pow_nonneg hn _)) (by positivity)).trans
  rw [← pow_add,← pow_mul X _ ((n+2)^C),← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by linarith) (exponent_room C n)

end Numerics
end Scales.Double.Approx
