import DEntCost
import DEntTV
import DEntPhase

/-!
# Uniform inputs and deterministic letters
-/

noncomputable section
namespace Scales.Double.Entropy
open Finset Scales.Upper.Fourier
open scoped ComplexConjugate

variable {p : ℕ} [NeZero p] {A B : Type} [Fintype A] [Fintype B]
local notation "F" => ZMod p
variable {μ : ZMod p × A → ℝ} {j : ℕ}

open scoped Classical

def mark (a : F → A) (z : F × A) : ℝ :=
  if a z.1 = z.2 then (p : ℝ)⁻¹ else 0

theorem mark_law (a : F → A) : Law (mark a) where
  nn z := by unfold mark; split <;> positivity
  total := by
    rw [Fintype.sum_prod_type]
    simp [mark, ZMod.card, NeZero.ne p]

theorem entropy_le_card {I : Type} [Fintype I] [Nonempty I] {q : I → ℝ} (h : Law q) :
    entropy q ≤ Real.log (Fintype.card I) := by
  have hk := kl_nonneg h (uniform_law I) (fun _ _ => by unfold uniform; positivity)
  simp only [kl, atom, uniform, Real.log_inv, mul_sub, sum_sub_distrib, ← sum_mul, h.total] at hk
  unfold entropy
  linarith

theorem mark_entropy (a : F → A) : entropy (mark a) = Real.log p := by
  have h (z : F × A) : mark a z * Real.log (mark a z) = mark a z * -Real.log p := by
    unfold mark
    split <;> simp
  rw [entropy]
  simp_rw [h, ← sum_mul, (mark_law a).total, one_mul, neg_neg]

theorem mark_cost (a : F → A) :
    Real.log (Fintype.card F) - condEntropy (mark a) ≤ Real.log (Fintype.card A) := by
  let _ : Nonempty A := ⟨a 0⟩
  rw [condEntropy, mark_entropy, ZMod.card, sub_sub_cancel]
  exact entropy_le_card (marginal_law (mark_law a))

def recode (π : B → A) (u : F) (z : F × B) : F × A := (z.1+u, π z.2)

theorem recode_draw {a : F → A} {b : F → B} {π : B → A} {u : F}
    (h : ∀ z, a (z+u) = π (b z)) (v : F) (g : F × A → ℝ) :
    ∑ z, draw (mark b) z v * g (recode π u z) = ∑ z, draw (mark a) z v * g z := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := F) (α₂ := A)]
  apply Fintype.sum_equiv (Equiv.addRight u)
  intro z
  change _ = ∑ i, draw (mark a) (z+u,i) v * g (z+u,i)
  simp [draw, mark, ite_mul, recode, show z+u-v = z-v+u by abel, h]

theorem recode_word {a : F → A} {b : F → B} {π : B → A} {u : F}
    (h : ∀ z, a (z+u) = π (b z)) (v : F) (j : ℕ) (g : Word F A j → ℝ) :
    ∑ w, likelihood (mark b) w v * g (recode π u ∘ w) =
      ∑ w, likelihood (mark a) w v * g w := by
  induction j with
  | zero =>
    simp only [likelihood, Fin.prod_univ_zero, one_mul]
    rw [Fintype.sum_unique, Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  | succ j ih =>
    have hc (w : Word F B j) (z : F × B) :
        recode π u ∘ Fin.cons z w = Fin.cons (recode π u z) (recode π u ∘ w) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [sum_cons, sum_cons (A := A)]
    simp only [hc, likelihood_cons, mul_assoc, ← mul_sum]
    rw [← ih]
    apply sum_congr rfl
    intro w _
    rw [recode_draw h v (fun z => g (Fin.cons z (recode π u ∘ w)))]

theorem refine_mult {a : F → A} {b : F → B} {π : B → A} {u : F}
    (h : ∀ z, a (z+u) = π (b z)) (j : ℕ) (r : F) :
    ‖mult (kernel (mark a) j) r‖ ≤ ‖mult (kernel (mark b) j) r‖ := by
  rw [mult_norm (mark_law a), mult_norm (mark_law b)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let f (w : Word F B j) := phase (mark a) r (recode π u ∘ w)
  apply le_trans _ (gain_le (mark_law b) r f)
  rw [← gain_phase (mark_law a), gain, gain]
  apply le_of_eq
  apply sum_congr rfl
  intro v _
  exact (recode_word h v j (fun w => payoff r v (phase (mark a) r w))).symm

#print axioms refine_mult

end Scales.Double.Entropy
