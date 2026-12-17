import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A common midpoint for repeated pairs. No symmetry of the bilinear form is
needed. The shifts in the two slots are multiples of one lifted slope.
The error from changing the lifts is measured separately modulo one.
-/
namespace Scales.Midpoint

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def correction (x y v : V) (i j a : ℝ) :=
  a • (x - y) - (i - j) • (a • v)

def inc (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x v : V) (a : ℝ) :=
  B (x + a • v) (x + a • v) - B x x

/-- Exact polarization identity for two finite differences. -/
theorem identity (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x y v : V) (i j a b : ℝ) :
    b * inc B x v a - a * inc B y v b -
      (B (correction x y v i j a) (b • v) + B (b • v) (correction x y v i j a)) =
    a * b * ((2 * i + a) - (2 * j + b)) * B v v := by
  simp only [inc, correction, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Distance from an integer is at most the prescribed error. -/
def Near (x ε : ℝ) : Prop := ∃ z : ℤ, |x - z| ≤ ε

namespace Near
variable {x y ε δ : ℝ}

theorem sub (hx : Near x ε) (hy : Near y δ) : Near (x - y) (ε + δ) := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := hy
  refine ⟨z - w, ?_⟩
  rw [Int.cast_sub, show x - y - (z - w : ℝ) = (x - z) - (y - w) by ring]
  exact (abs_sub _ _).trans (add_le_add hz hw)

theorem nat_mul (hx : Near x ε) (n : ℕ) : Near (n * x) (n * ε) := by
  obtain ⟨z,hz⟩ := hx
  refine ⟨n * z, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg n)]
  exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg n)

theorem small (hx : Near x ε) (h : |x| + ε < 1) : |x| ≤ ε := by
  obtain ⟨z,hz⟩ := hx
  have h1 : |(z : ℝ)| < 1 := by
    calc
      _ = |x - (x - z)| := by ring_nf
      _ ≤ |x| + |x - z| := abs_sub _ _
      _ < 1 := lt_of_le_of_lt (add_le_add le_rfl hz) h
  have h2 : |z| < 1 := by exact_mod_cast h1
  have h3 : z = 0 := by
    obtain ⟨_,_⟩ := abs_lt.mp h2
    omega
  simpa [h3] using hz

end Near

/-- A small, nonzero quadratic coefficient detects a difference of
midpoints. The slot bound applies to both right endpoints. -/
theorem common (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x y v : V)
    {i j a b k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hi : i + a ≤ k) (hj : j + b ≤ k) {ε δ : ℝ}
    (hx : Near (inc B x v a) ε) (hy : Near (inc B y v b) ε)
    (hc : Near (B (correction x y v i j a) ((b : ℝ) • v) +
      B ((b : ℝ) • v) (correction x y v i j a)) δ)
    (hlo : (b : ℝ) * ε + a * ε + δ < B v v)
    (hhi : 2 * (k : ℝ)^3 * B v v ≤ 1/2) :
    2 * i + a = 2 * j + b := by
  have h := ((hx.nat_mul b).sub (hy.nat_mul a)).sub hc
  rw [identity] at h
  let n : ℤ := (a : ℤ) * b * ((2 * i + a) - (2 * j + b))
  have hcast : (n : ℝ) =
      (a : ℝ) * b * ((2 * i + a) - (2 * j + b)) := by simp [n]
  rw [← hcast] at h
  by_contra hne
  have hn : n ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (by positivity) (by positivity))
    omega
  have h1 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have h2 : |(n : ℝ)| ≤ 2 * (k : ℝ)^3 := by
    have hh : |(2 * i + a : ℤ) - (2 * j + b)| ≤ 2 * k := by
      apply abs_le.mpr
      omega
    rw [hcast, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (a : ℝ) * b)]
    calc
      _ ≤ ((k : ℝ) * k) * (2 * k) := by
        apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
        · exact mul_le_mul (by exact_mod_cast show a ≤ k by omega)
            (by exact_mod_cast show b ≤ k by omega) (by positivity) (by positivity)
        · exact_mod_cast hh
      _ = _ := by ring
  have hpos : 0 < B v v := by
    obtain ⟨_,he⟩ := hx
    obtain ⟨_,hd⟩ := hc
    have hε := (abs_nonneg _).trans he
    have hδ := (abs_nonneg _).trans hd
    exact lt_of_le_of_lt (by positivity) hlo
  have hl : B v v ≤ |n * B v v| := by
    rw [abs_mul, abs_of_pos hpos]
    exact le_mul_of_one_le_left hpos.le h1
  have hu : |n * B v v| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos hpos]
    exact (mul_le_mul_of_nonneg_right h2 hpos.le).trans hhi
  exact (not_lt_of_ge (hl.trans (h.small (by linarith)))) hlo

/-- Bilinear form of a finite weighted list of ordered pairs of projections. -/
def form {ι : Type*} (S : Finset ι) (c : ι → ℝ) (P R : ι → V →ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ∑ t ∈ S, c t * P t x * R t y)
    (by intros; simp [mul_add, add_mul, Finset.sum_add_distrib])
    (by
      intros
      simp only [map_smul, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring)
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by
      intros
      simp only [map_smul, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring)

theorem form_apply {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (P R : ι → V →ₗ[ℝ] ℝ) (x y : V) :
    form S c P R x y = ∑ t ∈ S, c t * P t x * R t y := rfl

theorem Near.add {x y ε δ : ℝ} (hx : Near x ε) (hy : Near y δ) :
    Near (x + y) (ε + δ) := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := hy
  refine ⟨z + w, ?_⟩
  rw [Int.cast_add, show x + y - (z + w : ℝ) = (x - z) + (y - w) by ring]
  exact (abs_add_le _ _).trans (add_le_add hz hw)

theorem Near.int_mul {x ε K : ℝ} {z : ℤ} (hx : Near x ε) (hz : |(z : ℝ)| ≤ K) :
    Near (z * x) (K * ε) := by
  obtain ⟨w, hw⟩ := hx
  refine ⟨z * w, ?_⟩
  rw [Int.cast_mul, ← mul_sub, abs_mul]
  exact mul_le_mul hz hw (abs_nonneg _) ((abs_nonneg _).trans hz)

theorem Near.sum {ι : Type*} {S : Finset ι} {x : ι → ℝ} {ε : ℝ}
    (h : ∀ t ∈ S, Near (x t) ε) : Near (∑ t ∈ S, x t) (S.card * ε) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S ha ih =>
    have h' := (h a (Finset.mem_insert_self _ _)).add
      (ih (fun t ht => h t (Finset.mem_insert_of_mem ht)))
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm _ ε]
    exact h'

/-- When the integer correction coefficients are bounded by K, two
recorded endpoint phases per summand suffice, regardless of weight size. -/
theorem correction_bound {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (P R : ι → V →ₗ[ℝ] ℝ) (z w : V) {K ε : ℝ}
    (hp : ∀ t ∈ S, ∃ u : ℤ, P t z = u ∧ |(u : ℝ)| ≤ K)
    (hr : ∀ t ∈ S, ∃ u : ℤ, R t z = u ∧ |(u : ℝ)| ≤ K)
    (hp' : ∀ t ∈ S, Near (c t * P t w) ε)
    (hr' : ∀ t ∈ S, Near (c t * R t w) ε) :
    Near (form S c P R z w + form S c P R w z) (2 * S.card * K * ε) := by
  rw [form_apply, form_apply, show 2 * S.card * K * ε =
    (S.card : ℝ) * (K * ε) + S.card * (K * ε) by ring]
  apply Near.add
  · apply Near.sum
    intro t ht
    obtain ⟨u,hu,hK⟩ := hp t ht
    rw [hu, mul_comm (c t), mul_assoc]
    exact (hr' t ht).int_mul hK
  · apply Near.sum
    intro t ht
    obtain ⟨u,hu,hK⟩ := hr t ht
    rw [hu, mul_comm _ (u : ℝ)]
    exact (hp' t ht).int_mul hK

/-- Scalar differences of a circle progression, with arbitrary lifts. -/
def Arc (x x' y y' : ℝ) (i j a b : ℕ) : Prop :=
  ∃ (d : ℝ) (m n r : ℤ), x' - x = a * d - m ∧ y' - y = b * d - n ∧
    x - y = ((i : ℝ) - j) * d - r

/-- If two short lifted differences come from the same progression,
their velocities agree. The change of origin has small integer correction. -/
theorem lift_arc {x x' y y' v η : ℝ} {i j a b k : ℕ}
    (ha : 0 < a) (hi : i + a ≤ k) (hj : j + b ≤ k)
    (h : Arc x x' y y' i j a b)
    (hx : x' - x = a * v) (hxy : |x - y| ≤ 2)
    (hx' : |x' - x| ≤ η) (hy' : |y' - y| ≤ η)
    (hη : η ≤ 1) (hk : 2 * (k : ℝ) * η < 1) :
    y' - y = b * v ∧ ∃ u : ℤ,
      (a : ℝ) * (x - y) - ((i : ℝ) - j) * (a * v) = u ∧ |(u : ℝ)| ≤ 3 * k := by
  obtain ⟨d,m,n,r,hm,hn,hr⟩ := h
  have hak : (a : ℝ) ≤ k := by exact_mod_cast show a ≤ k by omega
  have hbk : (b : ℝ) ≤ k := by exact_mod_cast show b ≤ k by omega
  constructor
  · have h0 : Near (b * (x' - x) - a * (y' - y)) 0 := by
      refine ⟨(a : ℤ) * n - b * m, ?_⟩
      rw [hm, hn]
      push_cast
      ring_nf
      exact le_rfl
    have h1 : |b * (x' - x) - a * (y' - y)| + 0 < 1 := by
      rw [add_zero]
      apply lt_of_le_of_lt _ hk
      rw [show 2 * (k : ℝ) * η = k * η + k * η by ring]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul hbk hx' (abs_nonneg _) (Nat.cast_nonneg _)
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul hak hy' (abs_nonneg _) (Nat.cast_nonneg _)
    have he := sub_eq_zero.mp (abs_nonpos_iff.mp (h0.small h1))
    rw [hx] at he
    apply mul_left_cancel₀ (by positivity : (a : ℝ) ≠ 0)
    rw [← he]
    ring
  · let u : ℤ := ((i : ℤ) - j) * m - a * r
    have hu : (a : ℝ) * (x - y) - ((i : ℝ) - j) * (a * v) = u := by
      rw [← hx, hr, hm]
      dsimp [u]
      push_cast
      ring
    refine ⟨u,hu,?_⟩
    rw [← hu, ← hx, show 3 * (k : ℝ) = k * 2 + k by ring]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul hak hxy (abs_nonneg _) (Nat.cast_nonneg _)
    · have hij : |(i : ℝ) - j| ≤ k := by
        exact_mod_cast (show |(i : ℤ) - j| ≤ k from abs_le.mpr (by omega))
      rw [abs_mul]
      exact (mul_le_mul hij (hx'.trans hη) (abs_nonneg _)
        (Nat.cast_nonneg _)).trans (mul_one _).le

def coord {σ : Type*} (s : σ) : (σ → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For a finite table of weighted products, fractional AP coordinates
and the recorded phases give the common midpoint conclusion once a
detecting quadratic form has been selected. Only the second pair's
endpoint phases are needed. -/
theorem circular_midpoint {σ ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (P R : ι → σ) (x x' y y' v : σ → ℝ) {i j a b k : ℕ} {η ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hi : i + a ≤ k) (hj : j + b ≤ k)
    (h : ∀ s, Arc (x s) (x' s) (y s) (y' s) i j a b)
    (hx : x' = x + (a : ℝ) • v) (hxy : ∀ s, |x s - y s| ≤ 2)
    (hx' : ∀ s, |x' s - x s| ≤ η) (hy' : ∀ s, |y' s - y s| ≤ η)
    (hη : η ≤ 1) (hk : 2 * (k : ℝ) * η < 1)
    (hp : ∀ t ∈ S, Near (c t * (y' (P t) - y (P t))) ε)
    (hr : ∀ t ∈ S, Near (c t * (y' (R t) - y (R t))) ε) :
    let B := form S c (fun t => coord (P t)) (fun t => coord (R t))
    Near (B x' x' - B x x) ε →
    Near (B y' y' - B y y) ε →
    (b : ℝ) * ε + a * ε + 2 * S.card * (3 * k) * ε < B v v →
    2 * (k : ℝ)^3 * B v v ≤ 1/2 →
    2 * i + a = 2 * j + b := by
  intro B hX hY hlo hhi
  have hv (s : σ) : x' s - x s = (a : ℝ) * v s := by
    rw [hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
  have hL := fun s => lift_arc ha hi hj (h s) (hv s) (hxy s) (hx' s) (hy' s) hη hk
  have hy : y' = y + (b : ℝ) • v := by
    funext s
    exact sub_eq_iff_eq_add'.mp (hL s).1
  rw [hx] at hX
  rw [hy] at hY
  apply common B x y v ha hb hi hj hX hY _ hlo hhi
  apply correction_bound S c (fun t => coord (P t)) (fun t => coord (R t))
  · exact fun t _ => (hL (P t)).2
  · exact fun t _ => (hL (R t)).2
  · intro t ht
    have hc := hp t ht
    rw [(hL (P t)).1] at hc
    exact hc
  · intro t ht
    have hc := hr t ht
    rw [(hL (R t)).1] at hc
    exact hc

#print axioms identity
#print axioms common
#print axioms form_apply
#print axioms correction_bound
#print axioms lift_arc
#print axioms circular_midpoint

end Scales.Midpoint
