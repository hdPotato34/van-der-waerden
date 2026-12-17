import WeylDifference
import Mathlib.Data.Fintype.Pi

/-! A finite product kernel. Its frequency samples are sums of 2t
vectors in [0,X²)^t. They fit in a box with X^(3t) labels. -/

noncomputable section
namespace Scales.Upper.Weyl.Kernel
open Finset

variable {t X R : ℕ}

abbrev Sample (t X : ℕ) := Fin t → Fin (2*t) → Fin (X^2)
abbrev Label (t X : ℕ) := Fin t → Fin (X^3)

def tag (hX : 2*t < X) (z : Sample t X) : Label t X := fun i =>
  ⟨∑ j, (z i j).val, by
    calc
      _ ≤ ∑ _j : Fin (2*t), X^2 := sum_le_sum fun j _ => (z i j).isLt.le
      _ = 2*t*X^2 := by simp
      _ < X*X^2 := Nat.mul_lt_mul_of_pos_right hX (pow_pos (by omega : 0 < X) _)
      _ = X^3 := by ring⟩

def form (θ : Fin t → ℝ) (a : Label t X) := ∑ i, ((a i).val:ℝ)*θ i

private def geo (L : ℕ) (x : ℝ) := ∑ n : Fin L, phase (n.val*x)

private theorem geo_eq (L : ℕ) (x : ℝ) :
    geo L x = expSum (fun n => ((n:ℝ)-1)*x) L := by
  unfold geo expSum
  rw [← Fin.sum_univ_eq_sum_range]
  simp

private theorem geo_small (x : ℝ) (hR : 0 < R) (hX : R ≤ X)
    (hx : 1/(R:ℝ) < |x-round x|) :
    (X:ℝ)*‖geo (X^2) x‖ ≤ ((X^2 : ℕ):ℝ) := by
  have hh (n : ℕ) : (((n+1:ℕ):ℝ)-1)*x = ((n:ℝ)-1)*x+x := by push_cast; ring
  rw [geo_eq, Nat.cast_pow, sq (X:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans _ (show (R:ℝ) ≤ X by exact_mod_cast hX)
  have h := (mul_le_mul_of_nonneg_right hx.le (norm_nonneg _)).trans
    (affine (P := fun n => ((n:ℝ)-1)*x) hh (X^2))
  rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one] at h
  exact h

private theorem phase_sum {I : Type} [Fintype I] (f : I → ℝ) :
    phase (∑ i, f i) = ∏ i, phase (f i) := by
  classical
  suffices h : ∀ S : Finset I, phase (∑ i ∈ S, f i) = ∏ i ∈ S, phase (f i) from h univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [phase]
  | insert i S hi ih => rw [sum_insert hi, prod_insert hi, phase_add, ih]

theorem factor (hX : 2*t < X) (θ : Fin t → ℝ) (y : ℝ) :
    ∑ z : Sample t X, phase (form θ (tag hX z)*y) =
      ∏ i, (geo (X^2) (y*θ i))^(2*t) := by
  have hh (i : Fin t) : (geo (X^2) (y*θ i))^(2*t) =
      ∑ z : Fin (2*t) → Fin (X^2), ∏ j, phase ((z j).val*(y*θ i)) := by
    rw [← Fintype.prod_sum (fun (_j : Fin (2*t)) (n : Fin (X^2)) => phase (n.val*(y*θ i)))]
    simp [geo]
  simp_rw [hh]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  simp only [form, tag, Nat.cast_sum, sum_mul, phase_sum]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  congr 1
  ring

theorem small (hX : 2*t < X) (hR : 0 < R) (hRX : R ≤ X) (θ : Fin t → ℝ)
    (y : ℝ) (h : ¬ ∀ i, ∃ b : ℤ, |y*θ i-b| ≤ 1/R) :
    ‖∑ z : Sample t X, phase (form θ (tag hX z)*y)‖^2 ≤
      (1/(X:ℝ)^(4*t)) * (Fintype.card (Sample t X):ℝ)^2 := by
  push Not at h
  obtain ⟨a,ha⟩ := h
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  let L := ((X^2:ℕ):ℝ)
  let f := fun i => ‖geo (X^2) (y*θ i)‖
  have hh : (X:ℝ)^(2*t) * (∏ i, f i^(2*t)) ≤ (Fintype.card (Sample t X):ℝ) := by
    have hcard : (Fintype.card (Sample t X):ℝ) = ∏ _i : Fin t, L^(2*t) := by
      simp [Sample, L]
    rw [hcard, ← mul_prod_erase _ _ (mem_univ a), ← mul_prod_erase univ
      (fun _i : Fin t => L^(2*t)) (mem_univ a), ← mul_assoc, ← mul_pow]
    have hfa : (X:ℝ)*f a ≤ L := geo_small _ hR hRX (ha _)
    have hfi (i : Fin t) : f i ≤ L := by unfold f; rw [geo_eq]; exact norm_expSum _ _
    have hnn (i : Fin t) : 0 ≤ f i := norm_nonneg _
    apply mul_le_mul (pow_le_pow_left₀ (mul_nonneg hx.le (hnn a)) hfa _)
    · exact prod_le_prod₀ (fun i _ => pow_nonneg (hnn i) _)
        fun i _ => pow_le_pow_left₀ (hnn i) (hfi i) _
    · exact prod_nonneg fun i _ => pow_nonneg (hnn i) _
    · unfold L
      positivity
  rw [factor, norm_prod, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
  simp only [norm_pow]
  rw [show 4*t = 2*t*2 by omega, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)) hh _

#print axioms factor
#print axioms small

end Scales.Upper.Weyl.Kernel
