import Base
import Midpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The unperturbed interval orbit. We use a common start for two
repetitions, so no phase of a scaled linear row is needed here. -/
namespace Scales.Table
noncomputable section
open Finset
open Int (fract)
open Scales.Midpoint

variable {D S : ℕ} {ι : Type}

private lemma integer_zero {u : ℤ} (h : |(u : ℝ)| < 1) : u = 0 := by
  have h' : |u| < 1 := by exact_mod_cast h
  obtain ⟨_,_⟩ := abs_lt.mp h'
  omega

/-- If all coordinate differences were too small, division by Q would
preserve integrality successively all the way up to the last coordinate. -/
theorem radix_torus_separation {Q n m : ℕ} (hQ : 0 < Q) (hn : n < m) (hm : m < Q^D) :
    ∃ i : Fin D, ∀ u : ℤ, 1 / (Q : ℝ) ≤ |radix D Q i * ((m : ℝ) - n) - u| := by
  by_contra! h
  have hq : 0 < (Q : ℝ) := by positivity
  have hi (j : ℕ) (hj : j ≤ D) :
      ∃ z : ℤ, ((m : ℝ) - n) / (Q : ℝ)^j = z := by
    induction j with
    | zero => exact ⟨(m : ℤ) - n, by simp⟩
    | succ j ih =>
      obtain ⟨z,hz⟩ := ih (by omega)
      obtain ⟨u,hu⟩ := h ⟨j,hj⟩
      have he : (Q : ℝ) * (radix D Q ⟨j,hj⟩ * ((m : ℝ) - n) - u) =
          ((z - Q * u : ℤ) : ℝ) := by
        rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← hz]
        simp only [radix, pow_succ]
        field_simp
      have hs : |((z - Q * u : ℤ) : ℝ)| < 1 := by
        rw [← he, abs_mul, abs_of_pos hq, mul_comm]
        exact (lt_div_iff₀ hq).mp hu
      have h0 := integer_zero hs
      refine ⟨u, ?_⟩
      rw [pow_succ, ← div_div, hz, sub_eq_zero.mp h0, Int.cast_mul, Int.cast_natCast]
      field_simp
  obtain ⟨z,hz⟩ := hi D le_rfl
  have hnm : (n : ℝ) < m := by exact_mod_cast hn
  have hm' : (m : ℝ) < (Q : ℝ)^D := by exact_mod_cast hm
  have hp : 0 < (z : ℝ) := hz ▸ div_pos (sub_pos.mpr hnm) (by positivity)
  have hl : (z : ℝ) < 1 := by
    rw [← hz, div_lt_one (by positivity)]
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans_lt hm'
  have : 0 < z := by exact_mod_cast hp
  have : z < 1 := by exact_mod_cast hl
  omega

theorem radix_separation {Q n m : ℕ} (hQ : 0 < Q) (hn : n < m) (hm : m < Q^D) :
    ∃ i : Fin D, 1 / (Q : ℝ) ≤
      |fract (radix D Q i * m) - fract (radix D Q i * n)| := by
  obtain ⟨i,hi⟩ := radix_torus_separation hQ hn hm
  refine ⟨i, ?_⟩
  have he := hi (⌊radix D Q i * m⌋ - ⌊radix D Q i * n⌋)
  rw [Int.cast_sub, mul_sub] at he
  simpa only [fract, sub_sub_sub_comm (radix D Q i * m) (⌊radix D Q i * m⌋ : ℝ)] using he

private lemma delta_small {x y : ℝ} {U : ℕ} (hu : 0 < U) (h : cell U x = cell U y) :
    |fract y - fract x| ≤ 1 / (U : ℝ) := by
  unfold cell at h
  rw [le_div_iff₀ (by positivity), mul_comm, ← abs_of_nonneg (Nat.cast_nonneg U : (0 : ℝ) ≤ U),
    ← abs_mul, mul_sub, abs_le]
  constructor <;> linarith only [congrArg (Int.cast : ℤ → ℝ) h, Int.floor_le ((U : ℝ) * fract x),
    Int.floor_le ((U : ℝ) * fract y), Int.lt_floor_add_one ((U : ℝ) * fract x),
    Int.lt_floor_add_one ((U : ℝ) * fract y)]

variable (T : Table D S ι) {U : ℕ} {θ : Fin D → ℝ} {n m : ℕ}

def displacement (θ : Fin D → ℝ) (n m : ℕ) (i : Fin D) : ℝ :=
  fract (θ i * m) - fract (θ i * n)

theorem label_coord (hu : 0 < U) (h : T.label U θ n = T.label U θ m) (i : Fin D) :
    |displacement θ n m i| ≤ 1 / (U : ℝ) :=
  delta_small hu (congrFun (congrArg Prod.fst h) i)

theorem label_row (hu : 0 < U) (h : T.label U θ n = T.label U θ m) (p : ι) :
    |T.vals θ m p - T.vals θ n p| ≤ 1 / (U : ℝ) :=
  delta_small hu (congrFun (congrArg (fun x => x.2.1) h) p)

theorem label_phase (hu : 0 < U) (h : T.label U θ n = T.label U θ m) (s : Fin (2*S+1)) :
    Near (T.energy s (T.vals θ m) - T.energy s (T.vals θ n)) (1 / (U : ℝ)) := by
  let x := T.energy s (T.vals θ n)
  let y := T.energy s (T.vals θ m)
  have he : cell U x = cell U y := congrFun (congrArg (fun z => z.2.2.2) h) s
  refine ⟨⌊y⌋ - ⌊x⌋, ?_⟩
  change |y - x - _| ≤ _
  rw [Int.cast_sub, show y - x - (⌊y⌋ - (⌊x⌋ : ℝ)) = fract y - fract x by unfold fract; ring]
  exact delta_small hu he

/-- Short projected differences coincide with the projection of the
coordinate differences. The latter use the same representatives at every row. -/
theorem lift_row (p : ι) (hnm : |T.vals θ m p - T.vals θ n p| ≤ 1/4)
    (hp : (dot (T.row p) (displacement θ n m))^2 ≤ 1/16) :
    T.vals θ m p - T.vals θ n p = dot (T.row p) (displacement θ n m) := by
  let u : ℤ := (∑ i, T.row p i * (⌊θ i * m⌋ - ⌊θ i * n⌋)) -
    (⌊dot (T.row p) θ * m⌋ - ⌊dot (T.row p) θ * n⌋)
  have he : T.vals θ m p - T.vals θ n p - dot (T.row p) (displacement θ n m) = u := by
    simp only [vals, fract, u, Int.cast_sub, Int.cast_sum, Int.cast_mul]
    suffices dot (T.row p) θ * m - dot (T.row p) θ * n -
        (∑ i, (T.row p i : ℝ) * (fract (θ i * m) - fract (θ i * n))) =
        ∑ i, (T.row p i : ℝ) * (⌊θ i * m⌋ - (⌊θ i * n⌋ : ℝ)) by
      unfold dot at this ⊢; unfold displacement; unfold fract at this ⊢
      linarith only [this]
    simp only [dot, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold fract
    ring
  have h' : |dot (T.row p) (displacement θ n m)| ≤ 1/4 := by
    rw [abs_le]
    constructor <;> nlinarith only [hp]
  have h0 : u = 0 := by
    apply integer_zero
    rw [← he]
    exact (abs_sub _ _).trans_lt ((add_le_add hnm h').trans_lt (by norm_num))
  rw [h0, Int.cast_zero] at he
  exact sub_eq_zero.mp he

end
end Scales.Table
