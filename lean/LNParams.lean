import LNCost
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integer parameters. The depth t can be truncated for a short progression. -/
namespace Scales.Convolution.Num

def K (u : ℕ) : ℕ := 2^(6*u^8)
def n (u : ℕ) : ℕ := u^2
def widthLog (u t : ℕ) : ℕ := (6*u^8 - t^2/2 - u^7)/u^2
def b (u t : ℕ) : ℕ := 2^(widthLog u t)
def B (u t : ℕ) : ℕ := K (u+3) ^ (100 * b u t ^ 2)
def D (u t : ℕ) : ℕ := 5^t * b u t
def H (u t : ℕ) : ℕ := 100*n u*D u t+2
def T (u : ℕ) : ℕ := 32*u^12
def m (u t : ℕ) : ℕ := D u t ^ n u
def w (u : ℕ) : ℕ := n u * (T u + 1) * (300*n u + 1)
def v (u t : ℕ) : ℕ := m u t * 2^((t+5)*(t+6)/2)
def Q (u t : ℕ) : ℕ := B u t ^ ((b u t ^ n u)^t)
def E (u : ℕ) : ℕ := 6*u^8 - u^7/2


variable {u t : ℕ}

theorem upos (hu : 65536 ≤ u) : 0 < u := by omega

theorem monoPow (hu : 65536 ≤ u) {i j : ℕ} (h : i ≤ j) : u^i ≤ u^j :=
  Nat.pow_le_pow_right (upos hu) h

theorem upow (hu : 65536 ≤ u) (j : ℕ) : 1 ≤ u^j :=
  pow_pos (upos hu) _

theorem ratio (hu : 65536 ≤ u) (j : ℕ) :
    65536 * u^j ≤ u^(j+1) := by
  rw [pow_succ', Nat.mul_comm u, Nat.mul_comm 65536]
  exact Nat.mul_le_mul_left _ hu

theorem depth_sq (ht : t ≤ 2*u^4) : t^2 ≤ 4*u^8 :=
  (Nat.pow_le_pow_left ht 2).trans (le_of_eq (by ring))

theorem width_bounds (hu : 65536 ≤ u) (_ht : t ≤ 2*u^4) :
    widthLog u t * n u ≤ 6*u^8 - t^2/2 - u^7 ∧
    6*u^8 ≤ widthLog u t * n u + t^2/2 + 2*u^7 := by
  let X := 6*u^8 - t^2/2 - u^7
  unfold widthLog n
  constructor
  · exact Nat.div_mul_le_self _ _
  · have h := Nat.div_add_mod' X (u^2)
    have h' := Nat.mod_lt X (upow hu 2)
    have h2 := monoPow hu (by decide : 2 ≤ 7)
    unfold X at h h'
    omega

theorem width_log (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) :
    2*u^6 ≤ widthLog u t ∧ widthLog u t ≤ 6*u^6 := by
  obtain ⟨h1,h2⟩ := width_bounds hu ht
  have h3 := depth_sq ht
  have h4 := monoPow hu (by decide : 7 ≤ 8)
  unfold n at h1 h2
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (upow hu 2)
    rw [show 2*u^6*u^2 = 2*u^8 by ring]
    omega
  · apply Nat.le_of_mul_le_mul_right _ (upow hu 2)
    rw [show 6*u^6*u^2 = 6*u^8 by ring]
    omega

theorem depth_le_b (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) : 2^t ≤ b u t :=
  Nat.pow_le_pow_right (by decide) (ht.trans
    ((Nat.mul_le_mul_left _ (monoPow hu (by decide : 4 ≤ 6))).trans (width_log hu ht).1))

theorem b_lower (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) : 2 ≤ b u t := by
  unfold b
  exact Nat.le_self_pow (by have := (width_log hu ht).1; have := upow hu 6; omega) _

theorem n_pos (hu : 65536 ≤ u) : 0 < n u := upow hu 2

theorem width_power (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) :
    (b u t ^ n u)^t ≤ 2^(T u) := by
  unfold b T
  rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc]
  apply Nat.pow_le_pow_right (by decide)
  have hw := (width_bounds hu ht).1.trans
    (show 6*u^8 - t^2/2 - u^7 ≤ 6*u^8 by omega)
  refine (Nat.mul_le_mul hw ht).trans ?_
  rw [show 6*u^8*(2*u^4) = 12*u^12 by ring]
  omega

theorem D_bound (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) :
    D u t ≤ 2^(12*u^6) := by
  have h4 := monoPow hu (by decide : 4 ≤ 6)
  have h6 := (width_log hu ht).2
  unfold D b
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 5 ≤ 2^3) t)).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem D_power (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) :
    D u t ≤ 2^(T u) := by
  have := monoPow hu (by decide : 6 ≤ 12)
  exact (D_bound hu ht).trans (Nat.pow_le_pow_right (by decide) (by unfold T; omega))

end Scales.Convolution.Num
