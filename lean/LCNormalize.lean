import LCExpansion
import WordFloor

/-! Once the integer arrays at a node are known, real parameters with
all coefficients in [0,1] suffice. The same representation encodes the
new carry array and all the bins at this node. -/
noncomputable section
namespace Scales.Convolution.Carry
open Finset
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {b : I → ℕ}


def Small (P : Basis I G k) (b : I → ℕ) (M : ℕ) : Prop :=
  ∀ a : I → ℕ, (∀ i, a i ≤ b i) → ∀ j x, |P.run a j x| ≤ (M:ℤ)

def Bounded (L : Slot b → G → ℝ) : Prop := ∀ r i, |L r i| ≤ 1

theorem raw_eq (P : Basis I G k) (L : Slot b → G → ℝ) (j : Fin k) (x : G) :
    raw P b L j x =
      ∑ ai : Slot b × G, (P.run (val ai.1) j (x-ai.2):ℝ) * L ai.1 ai.2 := by
  rw [raw,Finset.sum_apply,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  rw [star_comm,starSum]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem Representation.norm {P : Basis I G k} {y : Fin k → G → ℝ}
    (h : Representation P b y) :
    ∃ L : Slot b → G → ℝ, Bounded L ∧ ∀ j x, y j x = Int.fract (raw P b L j x) := by
  obtain ⟨L,hL⟩ := h
  refine ⟨fun r i => Int.fract (L r i),fun r i => ?_,fun j x => ?_⟩
  · rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · let m : ℤ := ∑ ai : Slot b × G, P.run (val ai.1) j (x-ai.2)*⌊L ai.1 ai.2⌋
    have he : raw P b (fun r i => Int.fract (L r i)) j x = raw P b L j x - (m:ℝ) := by
      rw [raw_eq,raw_eq]
      simp only [m,Int.fract,mul_sub,Int.cast_sum,Int.cast_mul,sum_sub_distrib]
    rw [hL,he,Int.fract_sub_intCast]

open Scales.Word Pinning
variable {P : Basis I G k} {M U : ℕ} {X : Type}

def indexL (L : X → Slot b → G → ℝ) (x : X) (ri : Slot b × G) := L x ri.1 ri.2

theorem raw_rep (hP : Small P b M) (U : ℕ)
    (L : X → Slot b → G → ℝ) (ji : Fin k × G) :
    Rep (indexL L) (fun x => (U:ℝ)*raw P b (L x) ji.1 ji.2) (U*M) := by
  refine ⟨fun ri => (U:ℤ)*P.run (val ri.1) ji.1 (ji.2-ri.2),fun ri => ?_,fun x => ?_⟩
  · dsimp only
    rw [abs_mul,Nat.cast_mul,abs_of_nonneg (by simp : 0 ≤ (U:ℤ))]
    exact mul_le_mul_of_nonneg_left
      (hP (val ri.1) (fun i => Nat.le_of_lt_succ ((ri.1 i).isLt)) ji.1 (ji.2-ri.2)) (by simp)
  · dsimp only
    rw [raw_eq,Finset.mul_sum]
    exact sum_congr rfl fun ri _ => by simp only [indexL,Int.cast_mul,Int.cast_natCast,mul_assoc]

theorem coded_raw (hP : Small P b M) (U : ℕ)
    (L : X → Slot b → G → ℝ) (hL : ∀ x, Bounded (L x)) :
    Coded (fun x (ji : Fin k × G) => ⌊(U:ℝ)*raw P b (L x) ji.1 ji.2⌋)
      (Word.size (k * Fintype.card G) (Fintype.card (Slot b) * Fintype.card G)
        (U*M) ^ (Fintype.card (Slot b) * Fintype.card G)) := by
  have hv : ∀ x r, |indexL L x r| ≤ 1 := fun x r => hL x r.1 r.2
  have e := floors (v:=indexL L) (I:=Fin k × G) (a:=U*M)
    (fun x ji => (U:ℝ)*raw P b (L x) ji.1 ji.2) hv (raw_rep hP U L)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_prod] at e
  exact e

theorem carry_bound (hP : Small P b M) {L : Slot b → G → ℝ} (hL : Bounded L)
    (j : Fin k) (x : G) :
    |carry P b L j x| ≤ ((Fintype.card (Slot b) * Fintype.card G * M + 1:ℕ):ℤ) := by
  let m := Fintype.card (Slot b) * Fintype.card G * M
  have hb : |raw P b L j x| ≤ (m:ℝ) := by
    rw [raw_eq]
    calc
      _ ≤ ∑ ai : Slot b × G, |(P.run (val ai.1) j (x-ai.2):ℝ)*L ai.1 ai.2| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Slot b × G, (M:ℝ) := by
        apply sum_le_sum
        intro ai _
        have ha := hP (val ai.1) (fun i => Nat.le_of_lt_succ (ai.1 i).isLt) j (x-ai.2)
        rw [abs_mul]
        exact (mul_le_mul (show |(P.run (val ai.1) j (x-ai.2):ℝ)| ≤ M by exact_mod_cast ha)
          (hL _ _) (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (mul_one _)
      _ = _ := by simp [m]
  rw [carry,abs_neg]
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  have l := Int.floor_mono hl
  have u := Int.floor_mono hu
  rw [← Int.cast_natCast, ← Int.cast_neg, Int.floor_intCast] at l
  rw [← Int.cast_natCast, Int.floor_intCast] at u
  change _ ≤ ((m+1:ℕ):ℤ)
  exact abs_le.mpr ⟨by omega,by omega⟩

end Scales.Convolution.Carry
