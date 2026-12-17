import LCStar
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Exponent vectors for products of the integer carry arrays. -/
noncomputable section
namespace Scales.Convolution.Carry
open Finset
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G] [Fintype G] {R : Type} [CommSemiring R]

variable {I : Type} [Fintype I] {k : ℕ}

abbrev Slot (b : I → ℕ) := ∀ i, Fin (b i + 1)
def val {b : I → ℕ} (r : Slot b) (i : I) := (r i).val

def next (b : I → ℕ) : Option I → ℕ
  | none => 2
  | some i => 2*b i

def put {b : I → ℕ} : Option (Slot b) → Option I → ℕ
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some r, some i => val r i

omit [Fintype I] in
theorem put_bound {b : I → ℕ} (r t : Option (Slot b)) (i : Option I) :
    put r i + put t i < next b i + 1 := by
  cases i <;> cases r <;> cases t <;> simp only [put,next,val] <;> omega

def merge {b : I → ℕ} (r t : Option (Slot b)) : Slot (next b) :=
  fun i => ⟨_,put_bound r t i⟩

omit [Fintype I] in
lemma val_merge {b : I → ℕ} (r t : Option (Slot b)) :
    val (merge r t) = put r + put t := rfl

theorem slots_card [DecidableEq I] (b : I → ℕ) :
    Fintype.card (Slot (next b)) ≤ 3*2^Fintype.card I*Fintype.card (Slot b) := by
  unfold Slot
  rw [Fintype.card_pi, Fintype.card_pi, Fintype.prod_option]
  simp only [Fintype.card_fin]
  simp only [next,Nat.reduceAdd,mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ i, (2*(b i + 1)) := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => by omega)
    _ = _ := by rw [Finset.prod_mul_distrib];simp

structure Basis (I : Type) (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) where
  run : (I → ℕ) → Fin k → G → ℤ
  unit : ∀ j, run 0 j = spike 1
  combine : ∀ a b j, run (a+b) j = starSum (run a j) (run b j)

namespace Basis

def extend (P : Basis I G k) (N : Fin k → G → ℤ) : Basis (Option I) G k where
  run r j := starSum (power (N j) (r none)) (P.run (fun i => r (some i)) j)
  unit j := by
    change starSum (power (N j) 0) (P.run 0 j) = spike 1
    rw [power,star_one,P.unit]
  combine r s j := by
    simp only [Pi.add_apply]
    rw [power_add,show (fun i => r (some i) + s (some i)) =
      (fun i => r (some i)) + (fun i => s (some i)) from rfl,P.combine,star_mix]

omit [Fintype I] in
theorem extend_some {b : I → ℕ} (P : Basis I G k) (N : Fin k → G → ℤ)
    (r : Slot b) (j : Fin k) : (P.extend N).run (put (some r)) j = P.run (val r) j := by
  change starSum (power (N j) 0) (P.run (val r) j) = _
  rw [power,star_one]

omit [Fintype I] in
theorem extend_none {b : I → ℕ} (P : Basis I G k) (N : Fin k → G → ℤ)
    (j : Fin k) : (P.extend N).run (put (b:=b) none) j = N j := by
  change starSum (power (N j) 1) (P.run 0 j) = _
  rw [power,power,P.unit,star_one',star_one']

end Basis

end Scales.Convolution.Carry
