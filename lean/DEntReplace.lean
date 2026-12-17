import DEntTest
import LocalAffine

/-!
# Replacing the moving letters along an ordinary step

For every start z the moving part is tested at z, while the stationary
part and the weight remain at z + v*i. Both arguments are uniform when
the start is uniform. The error thus uses two approximation estimates
and the phase variation of the actual spectrum.
-/

noncomputable section
namespace Scales.Double.Table
open Finset Entropy Scales.Upper Scales.Upper.CubeDefs Scales.Upper.Fourier
open scoped BigOperators Classical Real

variable {p n : ℕ} [Fact p.Prime] {A : Type} [Fintype A]
local notation "F" => ZMod p
local notation "L" => Vertex n → A
variable (P : Table p (n+1) A) (y : Fin n → ZMod p)

variable {M α : ℝ} {v W ℓ : ℕ}

private theorem char_nat (s : F) (j : ℕ) : χ (s*(j:F)) = χ s ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.cast_succ, mul_add, mul_one, χ_add, ih, pow_succ]

theorem row_phase {r : F} {j : ℕ} (hW : 0 < (W:ℝ)) (hj : j ≤ 2*W)
    (hr : ∃ a : ℤ, |((r*(v:F)).val:ℝ)/p - a| ≤ 1/(W:ℝ)^2) (z : F) :
    ‖χ (r*(z+(v:F)*(j:F))) - χ (r*z)‖ ≤ 16 / (W:ℝ) := by
  obtain ⟨a,ha⟩ := hr
  rw [mul_add, ← mul_assoc, χ_add, char_nat]
  apply (Frozen.phase_steps (norm_χ _).le (norm_χ _).le j).trans
  have h : ‖χ (r*(v:F)) - 1‖ ≤ 8 * (1/(W:ℝ)^2) :=
    (phase_bound _ a).trans (mul_le_mul (by linarith [Real.pi_le_four]) ha
      (abs_nonneg _) (by norm_num))
  apply (mul_le_mul (show (j:ℝ) ≤ 2*(W:ℝ) by exact_mod_cast hj) h (norm_nonneg _)
    (by positivity)).trans_eq
  field_simp
  ring

theorem row_poly_close (q : (L) → (L) → F → ℝ) (hW : 0 < (W:ℝ))
    (harc : LocalAffine.Arc (support q) (1/(W:ℝ)^2) (v:F))
    {j : ℕ} (hj : j ≤ 2*W) (z : F) (a b : L) :
    |q a b (z+(v:F)*(j:F)) - q a b z| ≤ (∑ r, ‖fourier (q a b) r‖) * (16 / (W:ℝ)) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
    inversion (fun x => (q a b x : ℂ)) (z+(v:F)*(j:F)), inversion (fun x => (q a b x : ℂ)) z,
    ← sum_sub_distrib, sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro r _
  rw [← mul_sub, norm_mul]
  change ‖fourier (q a b) r‖ * _ ≤ _
  by_cases he : fourier (q a b) r = 0
  · simp [he]
  exact mul_le_mul_of_nonneg_left
    (row_phase hW hj (harc r (mem_filter.mpr ⟨mem_univ r, a,b,he⟩)) z) (norm_nonneg _)

def rowPoly (M α : ℝ) :=
  gridPoly (C := fun _ => A) P.moving P.right M α y

theorem distance_bound (hM : 1 ≤ M) (hα : 0 < α) (hα' : α ≤ 1/4)
    (hcard : Real.log (Fintype.card (Vertex n → A)) ≤ M)
    (hW : 100 * Real.exp M / α ≤ W)
    (harc : LocalAffine.Arc (Entropy.spectrum (C := fun _ => A) P.moving P.right M α y)
      (1/(W:ℝ)^2) (v:F)) {j : ℕ} (hj : j ≤ 2*W) :
    (𝔼 z, P.distance y (z+(v:F)*(j:F)) z) ≤ 4*α := by
  let q := P.rowPoly y M α
  let err (x : F) := ∑ a, ∑ b, |P.rowLaw y a b x - q a b x|
  have he : (𝔼 x, err x) ≤ α := smooth_error
    (left (C := fun _ => A) P.moving y) (P.right y) hM hα hα' hcard hcard
  have he' : (𝔼 z, err (z+(v:F)*(j:F))) ≤ α :=
    (Fintype.expect_equiv (Equiv.addRight ((v:F)*j)) _ err (fun _ => rfl)).trans_le he
  have hm : ∑ a, ∑ b, ∑ r, ‖fourier (q a b) r‖ ≤ Real.exp M := smooth_mass
    (left (C := fun _ => A) P.moving y) (P.right y) hM hα hα' hcard hcard
  have hw : 0 < (W:ℝ) := (by positivity : 0 < 100 * Real.exp M / α).trans_le hW
  have hq (z : F) : ∑ a, ∑ b, |q a b (z+(v:F)*(j:F)) - q a b z| ≤ α := by
    apply (sum_le_sum (fun a _ => sum_le_sum (fun b _ =>
      row_poly_close q hw harc hj z a b))).trans
    simp only [← sum_mul]
    apply (mul_le_mul_of_nonneg_right hm (by positivity)).trans
    rw [← mul_div_assoc, div_le_iff₀ hw]
    linarith [(div_le_iff₀ hα).mp hW, Real.exp_pos M]
  have hpt (z : F) : P.distance y (z+(v:F)*(j:F)) z ≤ err (z+(v:F)*(j:F)) +
      (∑ a, ∑ b, |q a b (z+(v:F)*(j:F)) - q a b z|) + err z := by
    simp only [distance, err, ← sum_add_distrib]
    apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro b _
    rw [abs_sub_comm (P.rowLaw y a b z) (q a b z)]
    exact (abs_sub_le _ (q a b z) _).trans (add_le_add (abs_sub_le _ _ _) le_rfl)
  apply (expect_le_expect (s := univ) (fun z _ => hpt z)).trans
  rw [expect_add_distrib, expect_add_distrib]
  exact (add_le_add (add_le_add he' (expect_le univ_nonempty fun z _ => hq z)) he).trans
    (by linarith)

theorem replace_row [NeZero ℓ] {w : F → ℝ}
    (hM : 1 ≤ M) (hα : 0 < α) (hα' : α ≤ 1/4)
    (hcard : Real.log (Fintype.card (Vertex n → A)) ≤ M)
    (hw : ∀ x, |w x| ≤ 1) (hW : 100 * Real.exp M / α ≤ W)
    (harc : LocalAffine.Arc (Entropy.spectrum (C := fun _ => A) P.moving P.right M α y)
      (1/(W:ℝ)^2) (v:F)) (hℓ : ℓ ≤ 2*W) :
    (𝔼 x, 𝔼 t, w x * P.eval x (Fin.cons t y)) ≤
      (𝔼 z, 𝔼 i : Fin ℓ, 𝔼 t, w (z+(v:F)*(i.val:F)) * P.frozen y (z+(v:F)*(i.val:F)) z t) + 4*α := by
  conv_rhs => rw [expect_comm]
  have h (i : Fin ℓ) : (𝔼 x, 𝔼 t, w x * P.eval x (Fin.cons t y)) ≤
      (𝔼 z, 𝔼 t, w (z+(v:F)*(i.val:F)) * P.frozen y (z+(v:F)*(i.val:F)) z t) + 4*α := by
    let f (x : F) := 𝔼 t, w x * P.eval x (Fin.cons t y)
    have he : (𝔼 z, f (z+(v:F)*(i.val:F))) = 𝔼 x, f x :=
      Fintype.expect_equiv (Equiv.addRight ((v:F)*i.val)) _ f (fun _ => rfl)
    apply he.symm.trans_le
    apply le_trans _ (add_le_add le_rfl
      (P.distance_bound y hM hα hα' hcard hW harc (i.isLt.le.trans hℓ)))
    rw [← expect_add_distrib]
    exact expect_le_expect fun z _ => P.replace_point y hw _ _
  have hh := expect_le_expect (s := univ) (fun i _ => h i)
  simpa only [Fintype.expect_const, expect_add_distrib] using hh

#print axioms replace_row

end Scales.Double.Table
