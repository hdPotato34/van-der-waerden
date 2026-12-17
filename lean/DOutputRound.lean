import DOrderIterate

/-! A finite random displacement of the output bins lets one apply
the tower of signed estimates to arbitrary nonnegative post-processing
of a single approximant. No continuity of the post-processing is used. -/
noncomputable section
namespace Scales.Double.Order
open Scales.Upper Scales.Upper.CubeDefs Real Finset
open scoped BigOperators Classical

namespace Round
variable {m : ℕ}

def mark (m : ℕ) (x : ℝ) : ℕ := ⌊(m:ℝ)^2*x⌋₊
def slot (j : Fin m) (x : ℝ) : ℕ := (mark m x + j.val)/m
def read (j : Fin m) (x : ℝ) : ℝ := (slot j x:ℝ)/m

lemma tiles (hm : 0 < m) (b : ℕ) :
    ∑ j ∈ range m, (↑((b+j)/m) : ℝ) = b := by
  induction b with
  | zero =>
    rw [Nat.cast_zero]
    exact sum_eq_zero (fun j hj => by simp [Nat.div_eq_of_lt (mem_range.mp hj)])
  | succ b ih =>
    let f := fun j : ℕ => (↑((b+j)/m) : ℝ)
    have e (j : ℕ) : (↑((b+1+j)/m) : ℝ) = f (j+1) := by
      rw [show b+1+j = b+(j+1) by omega]

    have ht := sum_range_sub f m
    rw [sum_sub_distrib] at ht
    have h1 : f m - f 0 = 1 := by simp [f,Nat.add_div_right b hm]
    simp only [e,Nat.cast_succ]
    change ∑ j ∈ range m, f j = (b:ℝ) at ih
    linarith only [ht, h1, ih]

lemma slots (hm : 0 < m) (x : ℝ) :
    𝔼 j : Fin m, (slot j x : ℝ) = (mark m x:ℝ)/m := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  unfold slot
  rw [Fin.sum_univ_eq_sum_range (fun j => (↑((mark m x+j)/m) : ℝ)),tiles hm]

lemma mark_lo (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : (mark m x:ℝ) ≤ (m:ℝ)^2*x :=
  Nat.floor_le (by positivity)
lemma mark_hi (m : ℕ) (x : ℝ) : (m:ℝ)^2*x < (mark m x:ℝ) + 1 :=
  Nat.lt_floor_add_one _

lemma unit (j : Fin m) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ read j x ∧ read j x ≤ 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by have := j.isLt; omega)
  have hb : mark m x ≤ m^2 := by
    exact_mod_cast ((mark_lo m hx.1).trans (mul_le_of_le_one_right (by positivity) hx.2))
  have he : slot j x < m+1 := by
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    rw [add_mul,one_mul,← sq]
    omega
  unfold read
  exact ⟨by positivity, (div_le_one (by positivity)).mpr
    (by exact_mod_cast Nat.le_of_lt_succ he)⟩

lemma near (j : Fin m) {x : ℝ} (hx : 0 ≤ x) : |x - read j x| ≤ 1/(m:ℝ) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by have := j.isLt; omega)
  have hm' : 0 < (m:ℝ) := by positivity
  have h₁ : (slot j x:ℝ)*m ≤ (mark m x:ℝ) + j.val := by
    exact_mod_cast Nat.div_mul_le_self (mark m x + j.val) m
  have h₂ : (mark m x:ℝ)+j.val+1 ≤ (slot j x:ℝ)*m+m := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_div_mul_add (a:=mark m x + j.val) hm)
  have hj : (j.val:ℝ) < m := by exact_mod_cast j.isLt
  rw [read,abs_le]
  constructor
  · field_simp
    apply le_of_mul_le_mul_right _ hm'
    linarith only [h₁,mark_lo m hx,hj]
  · field_simp
    apply le_of_mul_le_mul_right _ hm'
    linarith only [h₂,mark_hi m x,Nat.cast_nonneg (α:=ℝ) j.val]

def costAt (j : Fin m) (x y : ℝ) : ℝ := if slot j x = slot j y then 0 else 1

lemma cost_le (hm : 0 < m) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (𝔼 j : Fin m, costAt j x y) ≤ m*|x-y|+1/(m:ℝ) := by
  have h : mark m x ≤ mark m y := Nat.floor_mono (by gcongr)
  have he (j : Fin m) : costAt j x y ≤ (slot j y:ℝ) - slot j x := by
    have he : slot j x ≤ slot j y := Nat.div_le_div_right (Nat.add_le_add_right h _)
    unfold costAt
    split
    · exact sub_nonneg.mpr (by exact_mod_cast he)
    · have h₁ : slot j x + 1 ≤ slot j y := by omega
      linarith [show (slot j x:ℝ)+1 ≤ slot j y by exact_mod_cast h₁]
  apply (expect_le_expect (fun j _ => he j)).trans
  rw [expect_sub_distrib, slots hm, slots hm,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)]
  field_simp
  linarith only [mark_lo m (hx.trans hxy), mark_hi m x]

lemma cost_bound (hm : 0 < m) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (𝔼 j : Fin m, costAt j x y) ≤ m*|x-y|+1/(m:ℝ) := by
  rcases le_total x y with e|e
  · exact cost_le hm hx e
  · have h (j : Fin m) : costAt j y x = costAt j x y := by unfold costAt; simp only [@eq_comm ℕ (slot j y) (slot j x)]
    simpa only [h,abs_sub_comm y x] using cost_le hm hy e

#print axioms cost_bound

lemma choose {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (hm : 0 < m) (T : X → ℝ) (P : X → Y → ℝ) (hT : ∀ x, 0 ≤ T x)
    (hP : ∀ x y, 0 ≤ P x y) (ha : (𝔼 x, 𝔼 y, |T x - P x y|) ≤ 5*(1/(m:ℝ)^2)) :
    ∃ j : Fin m, (𝔼 x, 𝔼 y, costAt j (T x) (P x y)) ≤ 6/(m:ℝ) := by
  let : NeZero m := ⟨hm.ne'⟩
  have hc : (𝔼 j : Fin m, 𝔼 x, 𝔼 y, costAt j (T x) (P x y)) ≤ 6/(m:ℝ) := by
    rw [expect_comm]
    have he (x : X) : (𝔼 j : Fin m, 𝔼 y, costAt j (T x) (P x y)) ≤
        (m:ℝ)*(𝔼 y, |T x - P x y|) + 1/(m:ℝ) := by
      rw [expect_comm]
      apply (expect_le_expect (fun y _ => cost_bound hm (hT x) (hP x y))).trans
      simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const,le_refl]
    apply (expect_le_expect (fun x _ => he x)).trans
    rw [expect_add_distrib,← mul_expect,Fintype.expect_const]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) le_rfl)
    field_simp
    norm_num
  obtain ⟨j,_,hj⟩ := exists_le_of_expect_le univ_nonempty hc
  exact ⟨j,hj⟩

end Round
end Scales.Double.Order
