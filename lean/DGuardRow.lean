import DGuardPexider
import DGuardRecover
import DEntWeight

/-! Row measures. All atom masses include the factor 1/p at the abscissa.
The law of the sum of two abscissae is the normalized convolution. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper Scales.Upper.LocalAffine TargetBohr CommonIncrements Finset
open Entropy (UnitWeight normal biasedConv)
open scoped Classical BigOperators

abbrev Pt (p : ℕ) := ZMod p × ZMod p
abbrev Row (p : ℕ) := ZMod p → ZMod p → ℝ
abbrev Duo (p : ℕ) := Pt p × Pt p

variable {p : ℕ} [Fact p.Prime] {β : ℝ}
local notation "F" => ZMod p

def col (X : Row p) (a : F) := ∑ r, X a r
def atom (X : Row p) (x : Pt p) := X x.1 x.2 / p
def mass (X : Row p) := ∑ x, atom X x
def tilt (A X : Row p) (d a r : F) := A a r * square (col X) (a+d)
def both (A B : Row p) (z : Duo p) := atom A z.1 * atom B z.2
def normPair (A B : Row p) (z : Duo p) := both A B z / (mass A * mass B)
def absc (z : Duo p) := z.1.1 + z.2.1
def ordn (z : Duo p) := z.1.2 + z.2.2

variable {X A B : Row p}

theorem prime_pos : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos

theorem col_bounds (h : Mask.Row X) (a : F) : 0 ≤ col X a ∧ col X a ≤ 1 :=
  ⟨sum_nonneg fun _ _ => h.1 _ _, h.2 _⟩

theorem atom_nn (h : Mask.Row X) (x : Pt p) : 0 ≤ atom X x :=
  div_nonneg (h.1 _ _) (Nat.cast_nonneg _)

theorem mass_eq (X : Row p) : mass X = 𝔼 a, col X a := by
  rw [mass,Fintype.sum_prod_type,Fintype.expect_eq_sum_div_card,ZMod.card]
  simp only [atom,col,div_eq_mul_inv,sum_mul]

theorem mass_bounds (h : Mask.Row X) : 0 ≤ mass X ∧ mass X ≤ 1 := by
  rw [mass_eq]
  exact ⟨expect_nonneg (fun a _ => (col_bounds h a).1),
    expect_le univ_nonempty (fun a _ => (col_bounds h a).2)⟩

theorem square_bounds (h : Mask.Row X) (a : F) :
    0 ≤ square (col X) a ∧ square (col X) a ≤ 1 := by
  refine ⟨expect_nonneg fun r _ =>
    mul_nonneg (col_bounds h _).1 (col_bounds h _).1,expect_le univ_nonempty fun r _ => ?_⟩
  exact (mul_le_of_le_one_right (col_bounds h _).1 (col_bounds h _).2).trans (col_bounds h _).2

theorem tilt_le (ha : Mask.Row A) (hx : Mask.Row X) (d a r : F) :
    tilt A X d a r ≤ A a r := mul_le_of_le_one_right (ha.1 _ _) (square_bounds hx _).2

theorem tilt_row (ha : Mask.Row A) (hx : Mask.Row X) (d : F) : Mask.Row (tilt A X d) :=
  ⟨fun _ _ => mul_nonneg (ha.1 _ _) (square_bounds hx _).1,
   fun a => (sum_le_sum fun r _ => tilt_le ha hx d a r).trans (ha.2 a)⟩

theorem col_tilt (X : Row p) (d : F) : col (tilt X X d) = paired (col X) d := by
  funext a
  simp only [col,tilt,paired,sum_mul]

theorem unit_col (ha : Mask.Row A) (hm : β ≤ mass A) : UnitWeight (col A) β :=
  ⟨col_bounds ha,hm.trans_eq (mass_eq _)⟩

theorem both_sum (A B : Row p) : ∑ z, both A B z = mass A * mass B := by
  rw [Fintype.sum_prod_type]
  simp only [both,mass,sum_mul,mul_sum]
  exact sum_comm

theorem pair_law (ha : Mask.Row A) (hb : Mask.Row B)
    (ha' : 0 < mass A) (hb' : 0 < mass B) : Law (normPair A B) := by
  refine ⟨fun _ => div_nonneg (mul_nonneg (atom_nn ha _) (atom_nn hb _)) (by positivity),?_⟩
  simp only [normPair,div_eq_mul_inv,← sum_mul,both_sum]
  exact mul_inv_cancel₀ (by positivity)

theorem atom_proj (X : Row p) (s : F) : proj Prod.fst (atom X) s = col X s / p := by
  rw [proj,Fintype.sum_prod_type]
  rw [sum_comm]
  simp [atom,col,div_eq_mul_inv,sum_mul]

theorem proj_add {G P : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype P]
    (T : P → G) (A B : P → ℝ) (s : G) :
    proj (fun z : P × P => T z.1+T z.2) (fun z => A z.1*B z.2) s =
      ∑ v, proj T A v * proj T B (s-v) := by
  rw [proj,Fintype.sum_prod_type,proj_sum T A (fun v => proj T B (s-v))]
  apply sum_congr rfl
  intro x _
  simp only [proj,mul_sum,mul_ite,mul_zero,eq_sub_iff_add_eq',eq_comm]

theorem proj_both (A B : Row p) (s : F) :
    proj absc (both A B) s = (𝔼 v, col A v * col B (s-v)) / p := by
  unfold absc both
  rw [proj_add Prod.fst (atom A) (atom B) s,Fintype.expect_eq_sum_div_card,ZMod.card]
  simp only [atom_proj,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun v _ => by ring

theorem proj_norm (A B : Row p) (s : F) :
    proj absc (normPair A B) s = biasedConv (col A) (col B) s / p := by
  have hh : proj absc (normPair A B) s = proj absc (both A B) s / (mass A*mass B) := by
    simp only [proj,normPair,div_eq_mul_inv,sum_mul,ite_mul,zero_mul]
  rw [hh,proj_both,mass_eq,mass_eq,biasedConv,Entropy.prodConv]
  simp only [Entropy.normal,div_eq_mul_inv,mul_inv]
  simp only [expect_mul]
  exact expect_congr rfl fun v _ => by ring

theorem smooth_pair (A B : Row p) (d : F)
    (h : let g := biasedConv (col A) (col B)
         (𝔼 x, |g (x+d)-g x|) / 2 ≤ 1/2^45) :
    Smooth absc (normPair A B) d := by
  dsimp only at h
  rw [Fintype.expect_eq_sum_div_card,ZMod.card] at h
  unfold Smooth
  simp only [proj_norm,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  linarith

end Scales.Double.Guard
