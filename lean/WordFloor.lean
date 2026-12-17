import Pinning.Arrangement
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A simultaneous floor vector for integer linear forms is determined
by the product of the transpose matrix and the floor vector. This keeps
the exponent of the encoding linear in the number of parameters. -/

namespace Scales.Word
noncomputable section
open Finset Pinning
open scoped Classical

variable {X I R : Type} [Fintype R] {v : X → R → ℝ} {f g : X → ℝ}
  {a b : ℕ}

def Rep (v : X → R → ℝ) (f : X → ℝ) (a : ℕ) : Prop :=
  ∃ w : R → ℤ, (∀ r, |w r| ≤ (a : ℤ)) ∧ ∀ x, f x = ∑ r, (w r : ℝ) * v x r

theorem Rep.mono (hf : Rep v f a) (h : a ≤ b) : Rep v f b := by
  obtain ⟨w, hw, hfw⟩ := hf
  exact ⟨w, fun r => le_trans (hw r) (by exact_mod_cast h), hfw⟩

theorem Rep.coord (v : X → R → ℝ) (r : R) : Rep v (fun x => v x r) 1 := by
  refine ⟨fun i => if r = i then 1 else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split <;> simp
  · intro x
    simp

theorem Rep.add (hf : Rep v f a) (hg : Rep v g b) :
    Rep v (fun x => f x + g x) (a+b) := by
  obtain ⟨w, hw, hfw⟩ := hf
  obtain ⟨t, ht, hgt⟩ := hg
  refine ⟨fun i => w i + t i, fun i => ?_, fun x => ?_⟩
  · rw [Nat.cast_add]
    exact le_trans (abs_add_le _ _) (add_le_add (hw i) (ht i))
  · simp only [hfw, hgt, Int.cast_add, add_mul, sum_add_distrib]

theorem Rep.sub (hf : Rep v f a) (hg : Rep v g b) :
    Rep v (fun x => f x - g x) (a+b) := by
  obtain ⟨w, hw, hfw⟩ := hf
  obtain ⟨t, ht, hgt⟩ := hg
  refine ⟨fun i => w i - t i, fun i => ?_, fun x => ?_⟩
  · rw [Nat.cast_add]
    exact le_trans (abs_sub _ _) (add_le_add (hw i) (ht i))
  · simp only [hfw, hgt, Int.cast_sub, sub_mul, sum_sub_distrib]

theorem Rep.mul (hf : Rep v f a) (t : ℤ) (ht : |t| ≤ (b : ℤ)) :
    Rep v (fun x => (t : ℝ) * f x) (b*a) := by
  obtain ⟨w, hw, hfw⟩ := hf
  refine ⟨fun i => t * w i, fun i => ?_, fun x => ?_⟩
  · rw [Nat.cast_mul, abs_mul]
    exact mul_le_mul ht (hw i) (abs_nonneg _) (by simp)
  · simp only [hfw, Int.cast_mul, mul_sum, mul_assoc]

theorem Rep.sum {J : Type} (s : Finset J) (F : J → X → ℝ)
    (h : ∀ j, Rep v (F j) a) : Rep v (fun x => ∑ j ∈ s, F j x) (s.card*a) := by
  unfold Rep at h
  choose w hw he using h
  refine ⟨fun i => ∑ j ∈ s, w j i, fun i => ?_, fun x => ?_⟩
  · calc
      _ ≤ ∑ j ∈ s, |w j i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ s, (a : ℤ) := sum_le_sum fun j _ => hw j i
      _ = _ := by simp
  · simp only [he, Int.cast_sum, sum_mul]
    rw [sum_comm]

private theorem strict_floor {x y : ℝ} (h : ⌊x⌋ < ⌊y⌋) :
    0 < (x - y) * ((⌊x⌋ : ℝ) - ⌊y⌋) :=
  mul_pos_of_neg_of_neg (sub_neg.mpr (lt_of_not_ge fun e => h.not_ge (Int.floor_mono e)))
    (sub_neg.mpr (by exact_mod_cast h))

private theorem floor_pair (x y : ℝ) :
    0 ≤ (x - y) * ((⌊x⌋ : ℝ) - ⌊y⌋) ∧
    ((x - y) * ((⌊x⌋ : ℝ) - ⌊y⌋) = 0 → ⌊x⌋ = ⌊y⌋) := by
  rcases lt_trichotomy ⌊x⌋ ⌊y⌋ with h | h | h
  · exact ⟨(strict_floor h).le, fun z => ((strict_floor h).ne' z).elim⟩
  · simp [h]
  · rw [← neg_sub y x, ← neg_sub (⌊y⌋ : ℝ) (⌊x⌋ : ℝ), neg_mul_neg]
    exact ⟨(strict_floor h).le, fun z => ((strict_floor h).ne' z).elim⟩

variable [Fintype I]

private theorem inject {F : X → I → ℝ} (w : I → R → ℤ)
    (he : ∀ i x, F x i = ∑ r, (w i r : ℝ) * v x r) (x y : X)
    (hc : ∀ r, ∑ i, w i r * ⌊F x i⌋ = ∑ i, w i r * ⌊F y i⌋) :
    (fun i => ⌊F x i⌋) = fun i => ⌊F y i⌋ := by
  let d (i : I) : ℝ := (⌊F x i⌋ : ℝ) - ⌊F y i⌋
  have hz (r : R) : ∑ i, (w i r : ℝ) * d i = 0 := by
    simp only [d, mul_sub, sum_sub_distrib, sub_eq_zero]
    exact_mod_cast hc r
  have H : ∑ i, (F x i - F y i) * d i = 0 := by
    calc
      _ = ∑ i, ∑ r, (v x r - v y r) * ((w i r : ℝ) * d i) := by
        refine sum_congr rfl fun i _ => ?_
        rw [he i x, he i y, ← sum_sub_distrib, sum_mul]
        exact sum_congr rfl fun r _ => by ring
      _ = 0 := by rw [sum_comm]; simp only [← mul_sum, hz, mul_zero, sum_const_zero]
  funext i
  exact (floor_pair _ _).2 ((sum_eq_zero_iff_of_nonneg
    (fun t _ => (floor_pair (F x t) (F y t)).1)).mp H i (mem_univ i))

private theorem floor_bound (w : R → ℤ) (hw : ∀ r, |w r| ≤ (a : ℤ))
    (z : R → ℝ) (hz : ∀ r, |z r| ≤ 1) :
    |⌊∑ r, (w r : ℝ) * z r⌋| ≤ ((Fintype.card R * a + 1 : ℕ) : ℤ) := by
  have h : |∑ r, (w r : ℝ) * z r| ≤ ((Fintype.card R * a : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ r, |(w r : ℝ) * z r| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : R, (a : ℝ) := by
        refine sum_le_sum fun r _ => ?_
        rw [abs_mul]
        simpa only [mul_one] using mul_le_mul (show |(w r : ℝ)| ≤ a by exact_mod_cast hw r)
          (hz r) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by simp
  obtain ⟨hl,hu⟩ := abs_le.mp h
  apply abs_le.mpr
  constructor
  · have p := Int.floor_mono hl
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.floor_intCast] at p
    omega
  · have p := Int.floor_mono hu
    rw [← Int.cast_natCast, Int.floor_intCast] at p
    omega

def size (n r a : ℕ) := 2 * (n * (a * (r*a + 1))) + 1

theorem floors (F : X → I → ℝ) (hv : ∀ x r, |v x r| ≤ 1)
    (h : ∀ i, Rep v (fun x => F x i) a) :
    Coded (fun x i => ⌊F x i⌋) (size (Fintype.card I) (Fintype.card R) a ^ Fintype.card R) := by
  unfold Rep at h
  choose w hw he using h
  dsimp only at he
  let b := Fintype.card R * a + 1
  let m := Fintype.card I * (a * b)
  let c (x : X) (r : R) : ℤ := ∑ i, w i r * ⌊F x i⌋
  have hc (x : X) (r : R) : |c x r| ≤ (m : ℤ) := by
    calc
      _ ≤ ∑ i, |w i r * ⌊F x i⌋| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : I, (a : ℤ) * b := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul, he i x]
        exact mul_le_mul (hw i r) (floor_bound _ (hw i) _ (hv x)) (abs_nonneg _)
          (Nat.cast_nonneg _)
      _ = _ := by simp [m]
  let code (x : X) (r : R) : Fin (2*m+1) :=
    ⟨(c x r + m).toNat, by have := abs_le.mp (hc x r); omega⟩
  have hi (x y : X) (e : code x = code y) :
      (fun i => ⌊F x i⌋) = fun i => ⌊F y i⌋ := by
    refine inject (v := v) w he x y fun r => ?_
    have hval : (c x r + m).toNat = (c y r + m).toNat := congrArg Fin.val (congrFun e r)
    have := abs_le.mp (hc x r)
    have := abs_le.mp (hc y r)
    change c x r = c y r
    omega
  simpa only [Fintype.card_fun, Fintype.card_fin, size, m, b] using
    (Coded.of_code (out := fun x i => ⌊F x i⌋) code hi)

end
end Scales.Word
