import LCRoot
import LCExtend
import LNCost

/-! The total encoding cost along one path. -/
noncomputable section
namespace Scales.Convolution.Carry
open Finset
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {b : I → ℕ}

open Scales.Word

def types (s : ℕ) := 2^((s+5)*(s+6)/2)

theorem root_card : Fintype.card (Slot two) ≤ types 0 := by
  unfold Slot
  rw [Fintype.card_pi]
  simp [two,types]
  decide

theorem types_next {s : ℕ} (h : Fintype.card I = s+2)
    (hb : Fintype.card (Slot b) ≤ types s) :
    Fintype.card (Slot (next b)) ≤ types (s+1) := by
  refine (slots_card b).trans ?_
  rw [h]
  calc
    _ ≤ 2^2 * 2^(s+2) * types s := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) hb
    _ ≤ _ := by
      unfold types
      rw [← pow_add,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      ring_nf
      omega

theorem types_mono {s t : ℕ} (h : s ≤ t) : types s ≤ types t := by
  have he : (s+5)*(s+6) ≤ (t+5)*(t+6) := Nat.mul_le_mul (by omega) (by omega)
  exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right he)

theorem add_le_next {x M : ℕ} (hm : 2 ≤ M) {d : ℕ} (h : x ≤ M^d) :
    x+1 ≤ M^(d+1) := by
  have hp : 1 ≤ M^d := pow_pos (show 0 < M by omega) d
  calc
    _ ≤ M^d + M^d := Nat.add_le_add h hp
    _ = M^d * 2 := (mul_two _).symm
    _ ≤ _ := by rw [pow_succ];exact Nat.mul_le_mul_left _ hm

theorem size_le {M m a U : ℕ} (hm : 2 ≤ M)
    (hk : k ≤ M) (hg : m ≤ M) (ha : a ≤ M) (hu : U ≤ M) :
    Word.size (k*m) a (U*M) ≤ M^10 := by
  have h₁ : U*M ≤ M^2 := by rw [sq];exact Nat.mul_le_mul_right _ hu
  have h₂ : a*(U*M)+1 ≤ M^4 := by
    apply add_le_next (d:=3) hm
    rw [pow_succ']
    exact Nat.mul_le_mul ha h₁
  apply add_le_next (d:=9) hm
  calc
    _ ≤ M * ((M*M) * (M^2 * M^4)) :=
      Nat.mul_le_mul hm (Nat.mul_le_mul (Nat.mul_le_mul hk hg) (Nat.mul_le_mul h₁ h₂))
    _ = M^9 := by ring

def allowance (h : ℕ) := 16^(h+2)-16

theorem allowance_succ (h : ℕ) :
    10 + 16 * allowance h ≤ allowance (h+1) := by
  unfold allowance
  have h₁ : 16^2 ≤ 16^(h+2) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 16^(h+1+2) = 16^(h+2)*16 by rw [show h+1+2=h+2+1 by omega, pow_succ 16 (h+2)]]
  omega

theorem allowance_le {h t : ℕ} (hh : h ≤ t) :
    16 * allowance h ≤ 16^(t+3) := by
  refine (Nat.mul_le_mul_left 16 (Nat.sub_le (16^(h+2)) 16)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem work {M v h : ℕ} (hm : 0 < M) :
    M^(10*v) * (M^16)^(allowance h*v) ≤ M^(allowance (h+1)*v) := by
  rw [← pow_mul, ← pow_add,← mul_assoc,← add_mul]
  exact Nat.pow_le_pow_right hm (Nat.mul_le_mul_right _ (allowance_succ h))


end Scales.Convolution.Carry
