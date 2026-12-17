import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Integer rows for numerical packet transport. A row acts on an arbitrary additive
commutative group. The phase bound is specialized to residues, using a short
integer representative after multiplying by the physical step.
-/

noncomputable section
namespace Scales.Double.Transport
open Finset
open scoped Classical

variable {I J K G : Type} [AddCommGroup G]

def Rows [Fintype J] (M : I → J → ℤ) (a : ℝ) : Prop :=
  ∀ i, ∑ j, |(M i j : ℝ)| ≤ a

def mv [Fintype J] (M : I → J → ℤ) (v : J → G) (i : I) : G :=
  ∑ j, M i j • v j

def mm [Fintype J] (M : I → J → ℤ) (N : J → K → ℤ) (i : I) (k : K) : ℤ :=
  ∑ j, M i j * N j k

def eye (i j : I) : ℤ := if j = i then 1 else 0

variable [Fintype J] [Fintype K] {a b : ℝ} {M M' : I → J → ℤ} {N : J → K → ℤ}

theorem rows_eye [Fintype I] : Rows (eye (I := I)) 1 := by
  intro i
  rw [sum_eq_single i]
  · simp [eye]
  · intro j _ hji
    simp [eye, hji]
  · simp

theorem mv_eye [Fintype I] (v : I → G) : mv eye v = v := by
  funext i
  simp [mv, eye, ite_smul]

theorem mv_add (M : I → J → ℤ) (v w : J → G) :
    mv M (v + w) = mv M v + mv M w := by
  funext i
  simp only [mv, Pi.add_apply, smul_add, sum_add_distrib]

theorem add_mv (M M' : I → J → ℤ) (v : J → G) :
    mv (M + M') v = mv M v + mv M' v := by
  funext i
  simp only [mv, Pi.add_apply, add_smul, sum_add_distrib]

theorem mm_mv (M : I → J → ℤ) (N : J → K → ℤ) (v : K → G) :
    mv (mm M N) v = mv M (mv N v) := by
  funext i
  simp only [mv, mm, sum_smul, mul_smul, smul_sum]
  exact sum_comm

theorem Rows.mono (h : Rows M a) (hab : a ≤ b) : Rows M b :=
  fun i => (h i).trans hab

theorem Rows.add (h : Rows M a) (h' : Rows M' b) : Rows (M + M') (a+b) := by
  intro i
  refine le_trans ?_ (add_le_add (h i) (h' i))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [Pi.add_apply, Int.cast_add]
  exact abs_add_le _ _

theorem Rows.mul (h : Rows M a) (g : Rows N b) (hb : 0 ≤ b) :
    Rows (mm M N) (a*b) := by
  intro i
  simp only [mm, Int.cast_sum, Int.cast_mul]
  calc
    _ ≤ ∑ k, ∑ j, |(M i j : ℝ) * (N j k : ℝ)| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = ∑ j, |(M i j : ℝ)| * ∑ k, |(N j k : ℝ)| := by
      rw [sum_comm]
      simp only [abs_mul, mul_sum]
    _ ≤ ∑ j, |(M i j : ℝ)| * b :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (g j) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (h i) hb

/-- Small phase at step v, stated without a choice of fundamental domain. -/
def Small {p : ℕ} (v x : ZMod p) (δ : ℝ) : Prop :=
  ∃ z : ℤ, (z : ZMod p) = v*x ∧ |(z : ℝ)| ≤ δ*p

variable {p : ℕ} {v : ZMod p} {δ : ℝ}

theorem Rows.small (h : Rows M a) {e : J → ZMod p} (he : ∀ j, Small v (e j) δ)
    (hδ : 0 ≤ δ) (i : I) : Small v (mv M e i) (a*δ) := by
  choose z hz hz' using he
  refine ⟨∑ j, M i j * z j, ?_, ?_⟩
  · simp only [Int.cast_sum, Int.cast_mul, hz, mv, mul_sum, zsmul_eq_mul]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  · simp only [Int.cast_sum, Int.cast_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j, |(M i j : ℝ)| * (δ*p) := by
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hz' j) (abs_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (h i) (by positivity)

end Scales.Double.Transport
