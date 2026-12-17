import CubeDefs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Approximating a bounded dual test by one real dual function

Maximize the test pairing minus a multiple of the cube moment on the
real unit box. The derivative of the cube moment is given by the cube
with its base vertex omitted. At the maximum the sign of the residual
is a feasible endpoint, so the first variation bounds the L¹ error.
-/

noncomputable section
namespace Scales.Upper.Dualize
open Finset Filter Topology CubeDefs
open scoped BigOperators

variable {F : Type} [CommRing F] [Fintype F]

/-- Real dual function, with the base vertex omitted. -/
def dual (s : ℕ) (g : F → ℝ) (x : F) : ℝ :=
  𝔼 h : Fin s → F, ∏ ω ∈ univ.erase (fun _ : Fin s => false), g (x + offset h ω)

def delta (a : F) (g : F → ℝ) (x : F) := g x * g (x + a)

theorem dual_zero (g : F → ℝ) (x : F) : dual 0 g x = 1 := by
  have he : univ.erase (fun _ : Fin 0 => false) = ∅ := by
    ext ω
    simp [Subsingleton.elim ω (fun _ => false)]
  simp only [dual, he, prod_empty, Fintype.expect_const]

theorem dual_shift (s : ℕ) (g : F → ℝ) (x a : F) :
    dual s g (x+a) = dual s (fun y => g (y+a)) x := by
  unfold dual
  apply expect_congr rfl
  intro h _
  apply prod_congr rfl
  intro ω _
  rw [add_right_comm]

theorem ofReal_dual (s : ℕ) (g : F → ℝ) (x : F) :
    (dual s g x : ℂ) = mixed (n := s) (fun _ t => (g t : ℂ)) x := by
  simp only [dual, mixed, kernel, Complex.ofReal_expect, Complex.ofReal_prod]

theorem error_eq (s : ℕ) (M : ℝ) (V g : F → ℝ) :
    (𝔼 x, |V x - M * dual s g x|) =
      𝔼 x, ‖(V x : ℂ) - (M : ℂ) * mixed (n := s) (fun _ t => (g t : ℂ)) x‖ := by
  simp only [← ofReal_dual, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

theorem dual_succ (s : ℕ) (g : F → ℝ) (x : F) :
    dual (s+1) g x = 𝔼 a, g (x+a) * dual s (delta a g) x := by
  unfold dual
  simp only [mul_expect]
  rw [← expect_product', univ_product_univ]
  symm
  apply Fintype.expect_equiv (Fin.consEquiv (n := s) (fun _ => F))
  rintro ⟨a, h⟩
  rw [split_prod]
  change _ = g (x + offset (Fin.cons a h) (Fin.cons true (fun _ => false))) * _
  rw [offset_cons]
  simp only [ite_true, show offset h (fun _ => false) = 0 by simp [offset], add_zero]
  congr 1
  apply prod_congr rfl
  intro ω _
  change _ = g (x + offset (Fin.cons a h) (Fin.cons false ω)) *
    g (x + offset (Fin.cons a h) (Fin.cons true ω))
  simp [offset_cons, delta, add_comm a, add_assoc]

def energy (s : ℕ) (g : F → ℝ) := Progression.moment s (fun x => (g x : ℂ))

theorem energy_zero (g : F → ℝ) : energy 0 g = 𝔼 x, g x := by
  simp only [energy, Progression.moment, Complex.re_expect, Complex.ofReal_re]

theorem energy_succ (s : ℕ) (g : F → ℝ) :
    energy (s+1) g = 𝔼 a, energy s (delta a g) := by
  unfold energy
  rw [Progression.moment]
  unfold Progression.deriv
  simp only [Complex.conj_ofReal, delta, Complex.ofReal_mul]

theorem pairing (s : ℕ) (g : F → ℝ) :
    (𝔼 x, g x * dual s g x) = energy s g := by
  induction s generalizing g with
  | zero => simp [dual_zero, energy_zero]
  | succ s ih =>
    simp only [dual_succ, mul_expect, ← mul_assoc, energy_succ]
    rw [expect_comm]
    exact expect_congr rfl fun a _ => ih (delta a g)

private lemma deriv_expect {I : Type} [Fintype I] (A : I → ℝ → ℝ) (B : I → ℝ)
    (h : ∀ i, HasDerivAt (A i) (B i) 0) :
    HasDerivAt (fun t => 𝔼 i, A i t) (𝔼 i, B i) 0 := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (HasDerivAt.fun_sum fun i _ => h i).div_const _

private lemma reflected (s : ℕ) (g u : F → ℝ) :
    (𝔼 a, 𝔼 x, g x * u (x+a) * dual s (delta a g) x) =
    (𝔼 a, 𝔼 x, u x * g (x+a) * dual s (delta a g) x) := by
  apply Fintype.expect_equiv (Equiv.neg F)
  intro a
  apply Fintype.expect_equiv (Equiv.addRight a)
  intro x
  change _ = u (x+a) * g (x+a + -a) * dual s (delta (-a) g) (x+a)
  rw [dual_shift, add_neg_cancel_right, mul_comm (g x)]
  congr 2
  funext y
  simp [delta, mul_comm]

/-- The two faces give the same contribution after reflecting their common direction. -/
theorem energy_deriv (s : ℕ) (G : ℝ → F → ℝ) (u : F → ℝ)
    (h : ∀ x, HasDerivAt (fun t => G t x) (u x) 0) :
    HasDerivAt (fun t => energy s (G t))
      ((2:ℝ)^s * 𝔼 x, u x * dual s (G 0) x) 0 := by
  induction s generalizing G u with
  | zero =>
    simp only [energy_zero, dual_zero, pow_zero, one_mul, mul_one]
    exact deriv_expect (fun x t => G t x) u h
  | succ s ih =>
    let v (a x : F) := u x * G 0 (x+a) + G 0 x * u (x+a)
    have hd (a : F) := ih (fun t => delta a (G t)) (v a)
      (fun x => (h x).fun_mul (h (x+a)))
    let B (a : F) := (2:ℝ)^s * 𝔼 x, v a x * dual s (delta a (G 0)) x
    have H := deriv_expect (fun a t => energy s (delta a (G t))) B hd
    simp only [energy_succ]
    convert H using 1
    simp only [B, v, add_mul, expect_add_distrib, ← mul_expect]
    rw [reflected]
    simp only [dual_succ, mul_expect, ← mul_assoc]
    rw [expect_comm]
    simp only [mul_assoc, ← mul_expect]
    ring

theorem energy_continuous (s : ℕ) : Continuous (energy s (F := F)) := by
  induction s with
  | zero =>
    simp only [show energy 0 (F := F) = fun g => 𝔼 x, g x from funext energy_zero,
      Fintype.expect_eq_sum_div_card]
    exact (continuous_finsetSum _ fun x _ => continuous_apply x).div_const _
  | succ s ih =>
    rw [show energy (s+1) (F := F) = fun g => 𝔼 a, energy s (delta a g)
      from funext (energy_succ s)]
    simp only [Fintype.expect_eq_sum_div_card]
    apply Continuous.div_const
    apply continuous_finsetSum
    intro a _
    exact ih.comp (show Continuous (delta a (F := F)) from continuous_pi fun x =>
      (continuous_apply x).mul (continuous_apply (x+a)))

private lemma deriv_nonpos {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0)
    (hm : ∀ t : ℝ, 0 < t → t < 1 → f t ≤ f 0) : d ≤ 0 := by
  apply le_of_tendsto h.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
  rw [zero_add, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht))
    (sub_nonpos.mpr (hm t ht ht'))

def objective (s : ℕ) (M : ℝ) (V g : F → ℝ) : ℝ :=
  (𝔼 x, g x * V x) - M / 2^s * energy s g

private lemma objective_continuous (s : ℕ) (M : ℝ) (V : F → ℝ) :
    Continuous (objective s M V) := by
  unfold objective
  simp only [Fintype.expect_eq_sum_div_card]
  exact ((continuous_finsetSum _ fun x _ =>
    (continuous_apply x).mul continuous_const).div_const _).sub
      (continuous_const.mul (energy_continuous s))

theorem objective_deriv (s : ℕ) (M : ℝ) (V g u : F → ℝ) :
    HasDerivAt (fun t : ℝ => objective s M V (fun x => g x + t * u x))
      (𝔼 x, u x * (V x - M * dual s g x)) 0 := by
  let G (t : ℝ) (x : F) := g x + t * u x
  have h (x) : HasDerivAt (fun t => G t x) (u x) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (u x)).const_add (g x))
  have h1 := deriv_expect (fun x t => G t x * V x) (fun x => u x * V x)
    (fun x => (h x).mul_const (V x))
  have h2 := (energy_deriv s G u h).const_mul (M / 2^s)
  convert h1.sub h2 using 1
  · rfl
  rw [show G 0 = g by funext x; simp [G], ← mul_assoc,
    div_mul_cancel₀ _ (by positivity : (2:ℝ)^s ≠ 0), mul_expect, ← expect_sub_distrib]
  apply expect_congr rfl
  intro x _
  ring

omit [CommRing F] [Fintype F] in
private lemma segment (g u : F → ℝ) (hg : ∀ x, |g x| ≤ 1) (hu : ∀ x, |u x| ≤ 1)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    ∀ x, |g x + t * (u x - g x)| ≤ 1 := by
  intro x
  rw [show g x + t * (u x - g x) = (1-t)*g x + t*u x by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (sub_pos.mpr ht')]
  linarith only [mul_le_mul_of_nonneg_left (hg x) (sub_nonneg.mpr ht'.le),
    mul_le_mul_of_nonneg_left (hu x) ht.le]

/-- The one-sided first variation in the direction of the sign of the residual. -/
theorem variational (s : ℕ) (M : ℝ) (V : F → ℝ) :
    ∃ g : F → ℝ, (∀ x, |g x| ≤ 1) ∧
      (𝔼 x, |V x - M * dual s g x|) ≤ (𝔼 x, g x * V x) - M * energy s g := by
  let K : Set (F → ℝ) := Set.Icc (fun _ => -1) (fun _ => 1)
  have hk (g) : g ∈ K ↔ ∀ x, |g x| ≤ 1 := by
    simp only [K, Set.mem_Icc, Pi.le_def, abs_le, forall_and]
  obtain ⟨g, hg, hmax⟩ := (show IsCompact K from isCompact_Icc).exists_isMaxOn
    ⟨fun _ => 0, (hk _).mpr (by simp)⟩ (objective_continuous s M V).continuousOn
  refine ⟨g, (hk g).mp hg, ?_⟩
  let r (x) := V x - M * dual s g x
  let u (x) : ℝ := if 0 ≤ r x then 1 else -1
  have hu (x) : |u x| ≤ 1 := by unfold u; split <;> norm_num
  have he (x) : (u x - g x) * r x = |r x| - (g x * V x - M * (g x * dual s g x)) := by
    have hw : u x * r x = |r x| := by
      unfold u
      split
      · rename_i h; rw [abs_of_nonneg h, one_mul]
      · rename_i h; rw [abs_of_neg (lt_of_not_ge h), neg_one_mul]
    rw [sub_mul, hw]
    unfold r
    ring
  have hd := deriv_nonpos (objective_deriv s M V g (fun x => u x - g x))
    (fun t ht ht' => by
      simp only [zero_mul, add_zero]
      exact hmax ((hk _).mpr (segment g u ((hk g).mp hg) hu t ht ht')))
  change (𝔼 x, (u x - g x) * r x) ≤ 0 at hd
  simp only [he, expect_sub_distrib, ← mul_expect, pairing] at hd
  exact sub_nonpos.mp hd

/-- A real bounded test of dual norm at most one admits an L¹ approximation
by a single scaled real dual function. -/
theorem approximate {s : ℕ} {ε : ℝ} (hs : 2 ≤ s) (hε : 0 < ε) (_hε1 : ε ≤ 1)
    (V : F → ℝ) (hv : ∀ x, 0 ≤ V x ∧ V x ≤ 1)
    (ht : ∀ f : F → ℂ, ‖𝔼 t, f t * (V t : ℂ)‖ ≤ Progression.gowers s f) :
    ∃ g : F → ℝ, (∀ x, |g x| ≤ 1) ∧
      (𝔼 x, |V x - (2/ε)^(2^s : ℕ) * dual s g x|) ≤ ε := by
  obtain ⟨g, hg, herr⟩ := variational s ((2/ε)^(2^s : ℕ)) V
  refine ⟨g, hg, herr.trans ?_⟩
  let f := fun x => (g x : ℂ)
  have hm : 0 ≤ Progression.moment s f := by
    obtain _ | n := s
    · omega
    exact Progression.moment_nonneg n f
  have hb : (𝔼 x, g x * V x) ≤ Progression.gowers s f := by
    have he := ht f
    simp only [f, ← Complex.ofReal_mul, ← Complex.ofReal_expect, Complex.norm_real,
      Real.norm_eq_abs] at he
    exact (le_abs_self _).trans he
  by_cases h : Progression.gowers s f ≤ ε
  · exact (sub_le_self _ (mul_nonneg (by positivity) hm)).trans (hb.trans h)
  have hq : 1 ≤ 2/ε * Progression.gowers s f := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith only [h, hε]
  have hp := one_le_pow₀ hq (n := 2^s)
  rw [mul_pow, Progression.gowers, Real.rpow_inv_natCast_pow hm (by positivity)] at hp
  have hu : (𝔼 x, g x * V x) ≤ 1 := by
    rw [← Fintype.expect_const (ι := F) (1 : ℝ)]
    apply expect_le_expect
    intro x _
    exact (mul_le_of_le_one_left (hv x).1 (le_of_abs_le (hg x))).trans (hv x).2
  change 1 ≤ (2/ε)^(2^s : ℕ) * energy s g at hp
  linarith only [hp, hu, hε]

#print axioms error_eq
#print axioms dual_succ
#print axioms pairing
#print axioms energy_deriv
#print axioms variational
#print axioms approximate

end Scales.Upper.Dualize
