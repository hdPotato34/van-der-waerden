import DGuardRow

/-! Four and eight independent points. A single distinguished input can
be restricted before forming a pair of eight-term sums. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper LocalAffine TargetBohr CommonIncrements Finset
open scoped Classical BigOperators

abbrev Four (p : ℕ) := Duo p × Duo p
abbrev Eight (p : ℕ) := Four p × Four p

variable {p : ℕ} [Fact p.Prime] {A X Y : Row p}
local notation "F" => ZMod p

def quad (A X : Row p) (q : Four p) := both A X q.1 * both X X q.2
def oct (A X : Row p) (w : Eight p) := quad A X w.1 * quad X X w.2
def sx (q : Four p) := absc q.1 + absc q.2
def sy (q : Four p) := ordn q.1 + ordn q.2
def tx (w : Eight p) := sx w.1 + sx w.2
def ty (w : Eight p) := sy w.1 + sy w.2

def count (A X : Row p) (P : F → F → Prop) :=
  ∑ v, ∑ w, if tx v = tx w ∧ P (ty v) (ty w) then oct A X v * oct X X w else 0

def total (A X : Row p) := count A X (fun _ _ => True)
def errors (A X : Row p) := count A X (· ≠ ·)

omit [Fact p.Prime] in
theorem atom_mono (h : A ≤ X) (x : Pt p) : atom A x ≤ atom X x :=
  div_le_div_of_nonneg_right (h _ _) (Nat.cast_nonneg _)

theorem quad_nn (ha : Mask.Row A) (hx : Mask.Row X) (q : Four p) :
    0 ≤ quad A X q := by
  unfold quad both
  exact mul_nonneg (mul_nonneg (atom_nn ha _) (atom_nn hx _))
    (mul_nonneg (atom_nn hx _) (atom_nn hx _))

theorem oct_nn (ha : Mask.Row A) (hx : Mask.Row X) (w : Eight p) :
    0 ≤ oct A X w := mul_nonneg (quad_nn ha hx _) (quad_nn hx hx _)

theorem quad_mono {B : Row p} (ha : Mask.Row A) (hx : Mask.Row X)
    (ha' : A ≤ B) (hx' : X ≤ Y) (q : Four p) : quad A X q ≤ quad B Y q := by
  have hy (x) := (atom_nn hx x).trans (atom_mono hx' x)
  have hb (x) := (atom_nn ha x).trans (atom_mono ha' x)
  exact mul_le_mul (mul_le_mul (atom_mono ha' _) (atom_mono hx' _) (atom_nn hx _) (hb _))
    (mul_le_mul (atom_mono hx' _) (atom_mono hx' _) (atom_nn hx _) (hy _))
    (mul_nonneg (atom_nn hx _) (atom_nn hx _)) (mul_nonneg (hb _) (hy _))

theorem oct_mono {B : Row p} (ha : Mask.Row A) (hx : Mask.Row X)
    (ha' : A ≤ B) (hx' : X ≤ Y) (w : Eight p) : oct A X w ≤ oct B Y w :=
  mul_le_mul (quad_mono ha hx ha' hx' _) (quad_mono hx hx hx' hx' _)
    (quad_nn hx hx _) ((quad_nn ha hx _).trans (quad_mono ha hx ha' hx' _))

theorem count_mono {B : Row p} (ha : Mask.Row A) (hx : Mask.Row X)
    (ha' : A ≤ B) (hx' : X ≤ Y) (P : F → F → Prop) :
    count A X P ≤ count B Y P := by
  refine sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
  split
  · exact mul_le_mul (oct_mono ha hx ha' hx' _) (oct_mono hx hx hx' hx' _)
      (oct_nn hx hx _) ((oct_nn ha hx _).trans (oct_mono ha hx ha' hx' _))
  · exact le_rfl

theorem quad_sum (X : Row p) : ∑ q, quad X X q = mass X ^ 4 := by
  rw [Fintype.sum_prod_type]
  unfold quad
  simp only [← mul_sum,← sum_mul,both_sum]
  ring

theorem oct_sum (X : Row p) : ∑ q, oct X X q = mass X ^ 8 := by
  rw [Fintype.sum_prod_type]
  unfold oct
  simp only [← mul_sum,← sum_mul,quad_sum]
  ring

theorem total_proj (A X : Row p) :
    total A X = ∑ v, oct A X v * proj tx (oct X X) (tx v) := by
  unfold total count
  refine sum_congr rfl fun v _ => ?_
  simp only [proj,mul_sum,mul_ite,mul_zero,and_true,eq_comm]

theorem total_lower (X : Row p) : mass X ^ 16 ≤ p * total X X := by
  let g := proj tx (oct X X)
  have he : total X X = ∑ s, g s ^ 2 := by
    rw [total_proj,← proj_sum tx (oct X X) g]
    simp only [g,sq]
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : F => (1 : ℝ)) g
  simp only [one_mul,one_pow,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at hh
  rw [he,show 16 = 8 * 2 by decide,pow_mul,← oct_sum,← proj_total tx]
  exact hh

end Scales.Double.Guard
