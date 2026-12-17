import Quiet

/-! Width estimates for simultaneous product forms. The input width is
an integer power of the requested output precision. -/

namespace Scales.Upper.Boxes
open Return

def fuel (K d : ℕ) := K^(32^(d+1))

variable {K q d W : ℕ}

lemma fuel_base (hK : 8 ≤ K) (hq : q+1 ≤ K) :
    exponent (q+1) 1 + 1 ≤ fuel K 0 := by
  have he : exponent (q+1) 1 ≤ K^16 := calc
    _ ≤ K^(4*1+8)*K^4 := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_left hq _)
    _ = _ := by rw [← pow_add]
  have h := Nat.pow_lt_pow_right (by omega : 1 < K) (by decide : 16 < 32^(0+1))
  exact he.trans_lt h

lemma fuel_pos (hK : 1 ≤ K) (d : ℕ) : 1 ≤ fuel K d :=
  Nat.one_le_iff_ne_zero.mpr (by unfold fuel; positivity)

lemma degree_room (d : ℕ) : d+1 ≤ 32^(d+1) := by
  exact (Nat.lt_two_pow_self (n:=d+1)).le.trans (Nat.pow_le_pow_left (by decide) _)

lemma fuel_succ (hK : d+9 ≤ K) (hq : q+1 ≤ K) :
    (2 * fuel (K^2) d) * ((2*d+7) * exponent (q+1) (d+2) + 1) ≤ fuel K (d+1) := by
  have he : exponent (q+1) (d+2) ≤ K^(4*d+20) := calc
    _ ≤ K^(4*(d+2)+8)*K^4 := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_left hq _)
    _ = _ := by rw [← pow_add]; congr 1
  have hK' : 0 < K := by omega
  have h1 : 1 ≤ K^(4*d+20) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : 2*d+8 ≤ K^2 := by nlinarith
  have hs : (2*d+7) * exponent (q+1) (d+2) + 1 ≤ K^(2+(4*d+20)) := calc
    _ ≤ (2*d+7)*K^(4*d+20)+1*K^(4*d+20) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ he) (by simpa using h1)
    _ ≤ _ := by rw [← add_mul,pow_add K 2]; exact Nat.mul_le_mul_right _ h2
  calc
    _ ≤ (K * fuel (K^2) d) * K^(2+(4*d+20)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hs
    _ ≤ _ := by
      unfold fuel
      rw [← pow_mul, ← pow_succ', ← pow_add, pow_succ' 32 (d+1)]
      exact Nat.pow_le_pow_right (by omega) (by have := degree_room d; omega)

lemma width_succ (hK : d+9 ≤ K) (hq : q+1 ≤ K) (hw : 8 ≤ W) :
    let U := (W^2) ^ fuel (K^2) d
    let R := (2*U)^(d+2) * W^2
    R ^ exponent (q+1) (d+2) * U ≤ W ^ fuel K (d+1) := by
  intro U R
  have hK' : 0 < K := by omega
  have hu : W^2 ≤ U := Nat.le_self_pow
    (by have := fuel_pos (K:=K^2) (by exact Nat.one_le_iff_ne_zero.mpr (by positivity)) d; omega) _
  have hu' : 2 ≤ U := by nlinarith
  have hr : R ≤ U^(2*d+7) := by
    apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right U hu') (d+2)) hu)
    rw [← pow_two, ← pow_mul, ← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  apply le_trans (Nat.mul_le_mul_right U (Nat.pow_le_pow_left hr _))
  rw [← pow_mul, ← pow_succ]
  unfold U
  rw [← pow_mul W, ← pow_mul W]
  exact Nat.pow_le_pow_right (by omega) (fuel_succ hK hq)

#print axioms width_succ
end Scales.Upper.Boxes
