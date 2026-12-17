import Fourier
import Marginal

/-! Normalized masses of signed lists of sixteen points. -/
noncomputable section
namespace Scales.Upper.Mask
open Finset Fourier
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p]
local notation "F" => ZMod p

def sign (i : Fin 16) : ℤ := if i.val < 8 then 1 else -1

def signSum (x : Fin 16 → F) := ∑ i, (sign i : F) * x i

def R8 (V : F → F → ℝ) := (p : ℝ) * 𝔼 x : Fin 16 → F, ∑ r : Fin 16 → F,
  if signSum x = 0 ∧ signSum r = 0 then ∏ i, V (x i) (r i) else 0

def D8 (V : F → F → ℝ) := (p : ℝ) * 𝔼 x : Fin 16 → F, ∑ r : Fin 16 → F,
  if signSum x = 0 ∧ signSum r ≠ 0 then ∏ i, V (x i) (r i) else 0

def Row (V : F → F → ℝ) := (∀ x r, 0 ≤ V x r) ∧ (∀ x, ∑ r, V x r ≤ 1)

theorem R8_nn {V : F → F → ℝ} (hV : ∀ x r, 0 ≤ V x r) : 0 ≤ R8 V := by
  apply mul_nonneg (Nat.cast_nonneg _) (expect_nonneg _)
  intro x _
  apply sum_nonneg
  intro r _
  split
  · exact prod_nonneg fun _ _ => hV _ _
  · exact le_rfl

theorem D8_nn {V : F → F → ℝ} (hV : ∀ x r, 0 ≤ V x r) : 0 ≤ D8 V := by
  apply mul_nonneg (Nat.cast_nonneg _) (expect_nonneg _)
  intro x _
  apply sum_nonneg
  intro r _
  split
  · exact prod_nonneg fun _ _ => hV _ _
  · exact le_rfl

omit [NeZero p] in
theorem shift (x d : Fin 16 → F) (t : F) :
    signSum (x + t • d) = signSum x + t * signSum d := by
  simp only [signSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
    mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem primary_mass (f : F → ℝ) :
    (p:ℝ) * (𝔼 x : Fin 16 → F, if signSum x = 0 then f (x 1) else 0) = 𝔼 a, f a := by
  let d : Fin 16 → F := fun i => if i = 0 then 1 else 0
  have hd : signSum d = 1 := by simp [signSum, d, mul_ite, sign]
  let q (x : Fin 16 → F) := if signSum x = 0 then f (x 1) else 0
  have he : (𝔼 x, q x) = 𝔼 x, 𝔼 t : F, q (x + t • d) := by
    rw [expect_comm]
    exact (Fintype.expect_const _).symm.trans (expect_congr rfl fun t _ =>
      (Fintype.expect_equiv (Equiv.addRight (t • d)) _ q (fun _ => rfl)).symm)
  change (p:ℝ) * (𝔼 x, q x) = _
  rw [he, mul_expect]
  have eq (x : Fin 16 → F) : (p:ℝ) * (𝔼 t : F, q (x+t • d)) = f (x 1) := by
    rw [show (p:ℝ) = (Fintype.card F : ℝ) by rw [ZMod.card], Fintype.card_mul_expect]
    simp only [q, shift, hd, mul_one, add_eq_zero_iff_neg_eq, Pi.add_apply, Pi.smul_apply]
    simp [d]
  simp only [eq]
  exact Marginal.coordinate (Y := fun _ : Fin 16 => F) 1 f

theorem total_mass {V : F → F → ℝ} (hV : Row V) :
    R8 V + D8 V ≤ 𝔼 a, ∑ r, V a r := by
  rw [R8, D8, ← mul_add, ← expect_add_distrib, ← primary_mass (fun a => ∑ r, V a r)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply expect_le_expect
  intro x _
  rw [← sum_add_distrib]
  by_cases hx : signSum x = 0
  · rw [ite_eq_left hx]
    calc
      _ = ∏ i, ∑ r, V (x i) r := by
        rw [Fintype.prod_sum]
        apply sum_congr rfl
        intro r _
        by_cases hr : signSum r = 0 <;> simp [hx, hr]
      _ ≤ _ := by
        rw [← mul_prod_erase _ _ (mem_univ (1 : Fin 16))]
        exact mul_le_of_le_one_right (sum_nonneg fun _ _ => hV.1 _ _)
          (prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => hV.1 _ _) fun _ _ => hV.2 _)
  · simp [hx]

theorem R8_le {V : F → F → ℝ} (hV : Row V) :
    R8 V ≤ 𝔼 a, ∑ r, V a r :=
  (le_add_of_nonneg_right (D8_nn hV.1)).trans (total_mass hV)

theorem D8_le_one {V : F → F → ℝ} (hV : Row V) : D8 V ≤ 1 :=
  ((le_add_of_nonneg_left (R8_nn hV.1)).trans (total_mass hV)).trans
    (expect_le univ_nonempty fun _ _ => hV.2 _)

#print axioms total_mass

end Scales.Upper.Mask
