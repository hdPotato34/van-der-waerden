import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation of weighted pairs and marginals

All weights are finite sums on an additive commutative group. In the application
g s is the size of the fibre over s. A test is a conditional probability given
the projected positions, extended to all positions. It may assign value one
to empty destination fibres, so the estimates also control a failure symbol.
-/

noncomputable section
namespace Scales.Upper.Bohr
open Finset

variable {G : Type} [AddCommGroup G] [Fintype G]

def q (g : G → ℝ) (u : G) := ∑ t, g t * g (t + u)
def energy (g : G → ℝ) := ∑ u, q g u ^ 2
def mass (g : G → ℝ) (x : G) := ∑ t, g t * q g (t-x)

structure Hyp (g : G → ℝ) (a L p σ : ℝ) (d : G) : Prop where
  ha : 0 < a
  ha1 : a ≤ 1
  hL : 0 < L
  hσ : 0 ≤ σ
  card : (Fintype.card G : ℝ) = p
  nn : ∀ t, 0 ≤ g t
  bound : ∀ t, g t ≤ L
  total : ∑ t, g t = a * L * p
  shift : ∀ t, |g (t+d) - g t| ≤ σ * L

variable {g : G → ℝ} {a L p σ : ℝ} {d : G}

private theorem translate (f : G → ℝ) (d : G) : ∑ t, f (t+d) = ∑ t, f t := by
  let e : G ≃ G := ⟨(· + d), (· - d), fun t => add_sub_cancel_right t d,
    fun t => sub_add_cancel t d⟩
  exact Equiv.sum_comp e f

theorem Hyp.hp (h : Hyp g a L p σ d) : 0 < p := by
  rw [← h.card]
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)

theorem Hyp.q_nn (h : Hyp g a L p σ d) (u : G) : 0 ≤ q g u :=
  sum_nonneg fun _ _ => mul_nonneg (h.nn _) (h.nn _)

theorem Hyp.q_le (h : Hyp g a L p σ d) (u : G) : q g u ≤ a * L^2 * p := by
  calc
    _ ≤ ∑ t, g t * L := sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h.bound _) (h.nn _)
    _ = _ := by rw [← sum_mul, h.total]; ring

theorem Hyp.q_shift (h : Hyp g a L p σ d) (u : G) :
    |q g (u+d) - q g u| ≤ σ * a * L^2 * p := by
  unfold q
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ t, g t * (σ*L) := by
      apply sum_le_sum
      intro t _
      rw [← mul_sub, ← add_assoc, abs_mul, abs_of_nonneg (h.nn _)]
      exact mul_le_mul_of_nonneg_left (h.shift _) (h.nn _)
    _ = _ := by rw [← sum_mul, h.total]; ring

theorem Hyp.sum_q (h : Hyp g a L p σ d) : ∑ u, q g u = (a * L * p)^2 := by
  unfold q
  rw [sum_comm]
  have hs (t : G) : ∑ u, g (t+u) = a * L * p := by
    simp only [add_comm t, translate, h.total]
  simp only [← mul_sum, hs, ← sum_mul, h.total, sq]

theorem Hyp.energy_lower (h : Hyp g a L p σ d) :
    a^4 * L^4 * p^3 ≤ energy g := by
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : G => (1:ℝ)) (q g)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one,
    card_univ, h.card, h.sum_q] at hc
  apply le_of_mul_le_mul_left _ h.hp
  exact (show p * (a^4 * L^4 * p^3) = ((a * L * p)^2)^2 by ring).le.trans hc

theorem Hyp.energy_pos (h : Hyp g a L p σ d) : 0 < energy g :=
  lt_of_lt_of_le (mul_pos (mul_pos (pow_pos h.ha _) (pow_pos h.hL _))
    (pow_pos h.hp _)) h.energy_lower

/-- The weights of the ordered pairs sum to the number of quadruples. -/
theorem pair_total (g : G → ℝ) :
    ∑ s, ∑ t, g s * g t * q g (t-s) = energy g := by
  calc
    _ = ∑ s, ∑ u, g s * g (s+u) * q g u := by
      apply sum_congr rfl
      intro s _
      rw [← translate (fun t => g s * g t * q g (t-s)) s]
      simp only [add_sub_cancel_left, add_comm _ s]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [← sum_mul, sq]
      rfl

theorem Hyp.pair_error (h : Hyp g a L p σ d) :
    (∑ s, ∑ t, |g (s+d) * g (t+d) - g s * g t| * q g (t-s)) ≤
      2 * σ * a^2 * L^4 * p^3 := by
  calc
    _ ≤ ∑ s, ∑ t, (σ * L * (g (t+d) + g s)) * (a * L^2 * p) := by
      apply sum_le_sum
      intro s _
      apply sum_le_sum
      intro t _
      have he : |g (s+d) * g (t+d) - g s * g t| ≤ σ * L * (g (t+d) + g s) := by
        rw [show g (s+d) * g (t+d) - g s * g t =
            (g (s+d)-g s)*g (t+d) + (g (t+d)-g t)*g s by ring]
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_mul, abs_of_nonneg (h.nn _), abs_of_nonneg (h.nn _), mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (h.shift _) (h.nn _))
          (mul_le_mul_of_nonneg_right (h.shift _) (h.nn _))
      exact mul_le_mul he (h.q_le _) (h.q_nn _) ((abs_nonneg _).trans he)
    _ = _ := by
      have ht : ∑ t, g (t+d) = a*L*p := (translate g d).trans h.total
      simp only [← sum_mul, ← mul_sum, sum_add_distrib, ht, h.total, sum_const,
        nsmul_eq_mul, card_univ, h.card]
      ring

theorem Hyp.marginal_error (h : Hyp g a L p σ d) (x : G) :
    (∑ t, |g (t+d) * q g (t+d-x) - g t * q g (t-x)|) ≤ 2 * σ * a * L^3 * p^2 := by
  calc
    _ ≤ ∑ t, (σ * L * (a * L^2 * p) + g t * (σ * a * L^2 * p)) := by
      apply sum_le_sum
      intro t _
      rw [show g (t+d) * q g (t+d-x) - g t * q g (t-x) =
        (g (t+d)-g t) * q g (t+d-x) + g t * (q g (t+d-x)-q g (t-x)) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg (h.q_nn _), abs_of_nonneg (h.nn _)]
      have ht : t+d-x = t-x+d := by rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm]
      refine add_le_add (mul_le_mul (h.shift _) (h.q_le _) (h.q_nn _)
        (mul_nonneg h.hσ h.hL.le)) (mul_le_mul_of_nonneg_left ?_ (h.nn _))
      rw [ht]
      exact h.q_shift _
    _ = σ * a * L^3 * p^2 + a * (σ * a * L^3 * p^2) := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, h.card, ← sum_mul, h.total]
      ring
    _ ≤ _ := by
      have ha := h.ha
      have hp := h.hp
      have hL := h.hL
      have hσ := h.hσ
      linarith only [mul_le_of_le_one_left (show 0 ≤ σ * a * L^3 * p^2 by positivity) h.ha1]

/-- A test conditional on the two projected positions. -/
def pairAvg (g : G → ℝ) (f : G → G → ℝ) : ℝ :=
  (∑ s, ∑ t, g s * g t * q g (t-s) * f s t) / energy g

/-- A test on the second projected position conditional on the first. -/
def marginalAvg (g : G → ℝ) (x : G) (f : G → ℝ) : ℝ :=
  (∑ t, g t * q g (t-x) * f t) / mass g x

theorem Hyp.pair_unit (h : Hyp g a L p σ d) : pairAvg g (fun _ _ => 1) = 1 := by
  simp only [pairAvg, mul_one, pair_total, div_self h.energy_pos.ne']

theorem Hyp.mass_pos (h : Hyp g a L p σ d) {x : G}
    (hx : a^3 * L^3 * p^2 / 2 ≤ mass g x) : 0 < mass g x :=
  lt_of_lt_of_le (half_pos (mul_pos (mul_pos (pow_pos h.ha _) (pow_pos h.hL _))
    (pow_pos h.hp _))) hx

theorem Hyp.marginal_unit (h : Hyp g a L p σ d) {x : G}
    (hx : a^3 * L^3 * p^2 / 2 ≤ mass g x) : marginalAvg g x (fun _ => 1) = 1 := by
  unfold marginalAvg
  simp only [mul_one]
  exact div_self (h.mass_pos hx).ne'

private theorem translate_pair (f : G → G → ℝ) (d : G) :
    ∑ s, ∑ t, f (s+d) (t+d) = ∑ s, ∑ t, f s t := by
  simp only [translate]
  exact translate (fun s => ∑ t, f s t) d

/-- Total variation estimate for the joint law of projected positions.
The test can encode any further randomness conditional on those positions. -/
theorem Hyp.pair_tv (h : Hyp g a L p σ d) (f : G → G → ℝ)
    (hf : ∀ s t, |f s t| ≤ 1) :
    |pairAvg g f - pairAvg g (fun s t => f (s+d) (t+d))| ≤ 2 * σ / a^2 := by
  unfold pairAvg
  rw [← sub_div, abs_div, abs_of_pos h.energy_pos, div_le_div_iff₀ h.energy_pos (pow_pos h.ha _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left h.energy_lower
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.hσ))
  rw [show 2 * σ * (a^4 * L^4 * p^3) = 2 * σ * a^2 * L^4 * p^3 * a^2 by ring]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← translate_pair (fun s t => g s * g t * q g (t-s) * f s t) d, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ h.pair_error
  apply sum_le_sum
  intro s _
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro t _
  rw [add_sub_add_right_eq_sub, ← sub_mul, ← sub_mul, abs_mul, abs_mul,
    abs_of_nonneg (h.q_nn _)]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (h.q_nn _)) (hf _ _)

/-- Total variation estimate for the marginal law with a fixed first position. -/
theorem Hyp.marginal_tv (h : Hyp g a L p σ d) {x : G}
    (hx : a^3 * L^3 * p^2 / 2 ≤ mass g x) (f : G → ℝ) (hf : ∀ t, |f t| ≤ 1) :
    |marginalAvg g x f - marginalAvg g x (fun t => f (t+d))| ≤ 4 * σ / a^2 := by
  have hm := h.mass_pos hx
  unfold marginalAvg
  rw [← sub_div, abs_div, abs_of_pos hm, div_le_div_iff₀ hm (pow_pos h.ha _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h.hσ))
  rw [show 4 * σ * (a^3 * L^3 * p^2 / 2) = 2 * σ * a * L^3 * p^2 * a^2 by ring]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← translate (fun t => g t * q g (t-x) * f t) d, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (h.marginal_error x)
  apply sum_le_sum
  intro t _
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf _)

/-- Count either empty target as failure. The unshifted test f does
not need a specific value on pairs with an empty fibre. -/
theorem Hyp.pair_failure (h : Hyp g a L p σ d) (f : G → G → ℝ)
    (hf : ∀ s t, |f s t| ≤ 1) :
    pairAvg g (fun s t =>
      if g (s+d) = 0 ∨ g (t+d) = 0 then 1 else f (s+d) (t+d)) ≤
      pairAvg g f + 2 * σ / a^2 := by
  let F := fun s t => if g s = 0 ∨ g t = 0 then 1 else f s t
  have hF (s t) : |F s t| ≤ 1 := by
    unfold F
    split
    · norm_num
    · exact hf _ _
  have hbase : pairAvg g F = pairAvg g f := by
    unfold pairAvg
    congr 1
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro t _
    unfold F
    split
    next hst =>
      rcases hst with hs | ht
      · simp [hs]
      · simp [ht]
    next => rfl
  have he := (abs_le.mp (h.pair_tv F hF)).1
  rw [hbase] at he
  change pairAvg g (fun s t => F (s+d) (t+d)) ≤ _
  linarith only [he]

/-- After translating a conditional sample, missing target fibres
contribute one to its conditional failure probability. -/
theorem Hyp.marginal_failure (h : Hyp g a L p σ d) {x : G}
    (hx : a^3 * L^3 * p^2 / 2 ≤ mass g x) (f : G → ℝ) (hf : ∀ t, |f t| ≤ 1) :
    marginalAvg g x (fun t => if g (t+d) = 0 then 1 else f (t+d)) ≤
      marginalAvg g x f + 4 * σ / a^2 := by
  let F := fun t => if g t = 0 then 1 else f t
  have hF (t) : |F t| ≤ 1 := by
    unfold F
    split
    · norm_num
    · exact hf _
  have hbase : marginalAvg g x F = marginalAvg g x f := by
    unfold marginalAvg
    congr 1
    apply sum_congr rfl
    intro t _
    unfold F
    split
    next ht => simp [ht]
    next => rfl
  have he := (abs_le.mp (h.marginal_tv hx F hF)).1
  rw [hbase] at he
  change marginalAvg g x (fun t => F (t+d)) ≤ _
  linarith only [he]

/-- The first position satisfies the lower bound required for the
conditional estimate with probability at least one half. -/
theorem Hyp.low_mass (h : Hyp g a L p σ d) :
    pairAvg g (fun s _ => if mass g s < a^3 * L^3 * p^2 / 2 then 1 else 0) ≤ 1/2 := by
  let B := a^3 * L^3 * p^2 / 2
  have hb : 0 ≤ B := by
    have ha := h.ha
    have hp := h.hp
    have hL := h.hL
    unfold B
    positivity
  unfold pairAvg
  rw [div_le_iff₀ h.energy_pos]
  calc
    _ ≤ ∑ s, g s * B := by
      apply sum_le_sum
      intro s _
      by_cases hs : mass g s < a^3 * L^3 * p^2 / 2
      · simp only [hs, ite_true, mul_one]
        rw [show (∑ t, g s * g t * q g (t-s)) = g s * mass g s by
          simp only [mass, mul_assoc, mul_sum]]
        exact mul_le_mul_of_nonneg_left hs.le (h.nn _)
      · simp only [hs, ite_false, mul_zero, sum_const_zero]
        exact mul_nonneg (h.nn _) hb
    _ = 1/2 * (a^4 * L^4 * p^3) := by rw [← sum_mul, h.total]; unfold B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.energy_lower (by norm_num)

#print axioms pair_total
#print axioms Hyp.energy_lower
#print axioms Hyp.pair_tv
#print axioms Hyp.marginal_tv
#print axioms Hyp.pair_failure
#print axioms Hyp.marginal_failure
#print axioms Hyp.low_mass
end Scales.Upper.Bohr
