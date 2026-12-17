import DGridPredict
import Mathlib.Analysis.Normed.Group.Constructions

/-! A common prediction for all outputs. The coordinate used in the update
depends only on the current weights and the new rounded label. -/
noncomputable section
namespace Scales.Double.VectorGrid
open Real Finset Grid
open scoped BigOperators Classical

variable {J A U : Type} [Fintype J] [Nonempty J] [Fintype A] [Fintype U] [Nonempty U]

def pick (y b : J → ℝ) : J :=
  Classical.choose (exists_max_image univ (fun j => |y j - b j|) univ_nonempty)

theorem pick_max (y b : J → ℝ) (j : J) :
    |y j - b j| ≤ |y (pick y b) - b (pick y b)| :=
  (Classical.choose_spec (exists_max_image univ (fun j => |y j - b j|) univ_nonempty)).2
    j (mem_univ j)

theorem signed_gain (y z b : J → ℝ) {η : ℝ} (he : 0 < η)
    (hy : ∀ j, |z j - y j| ≤ 2*η/15) :
    η/3 * (‖z-b‖ - 4*η/15 - η/3) ≤
      (if b (pick y b) ≤ y (pick y b) then η/3 else -(η/3)) *
        (z (pick y b) - b (pick y b)) - (η/3)^2 := by
  have hd : ‖z-b‖ ≤ 2*η/15 + |y (pick y b) - b (pick y b)| := by
    rw [pi_norm_le_iff_of_nonempty]
    intro j
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact (abs_sub_le _ (y j) _).trans (add_le_add (hy j) (pick_max y b j))
  have h := abs_le.mp (hy (pick y b))
  split <;> rename_i hb
  · rw [abs_of_nonneg (sub_nonneg.mpr hb)] at hd
    have hl : ‖z-b‖ - 4*η/15 ≤ z (pick y b) - b (pick y b) := by linarith
    linarith only [mul_le_mul_of_nonneg_left hl he.le]
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hb))] at hd
    have hl : ‖z-b‖ - 4*η/15 ≤ -(z (pick y b) - b (pick y b)) := by linarith
    linarith only [mul_le_mul_of_nonneg_left hl he.le]

def pred (w : A → ℝ) (f : J → A → ℝ) : J → ℝ := fun j => prediction w (f j)

def update (w : A → ℝ) (f : J → A → ℝ) (η : ℝ) (y : J → ℝ) :=
  let j := pick y (pred w f)
  learn w (f j) (η/3) (y j)

theorem update_gain (w : A → ℝ) (f : J → A → ℝ) (L : U → A) (y z : J → ℝ)
    {η : ℝ} (he : 0 < η) (hy : ∀ j, |z j - y j| ≤ 2*η/15)
    (hz : ∀ j, (𝔼 u, f j (L u)) = z j) :
    (𝔼 u, w (L u)) + η/3 * (‖z - pred w f‖ - 4*η/15 - η/3) ≤
      𝔼 u, update w f η y (L u) := by
  simp only [update,learn,expect_sub_distrib,expect_add_distrib,← mul_expect,hz,Fintype.expect_const]
  rw [add_sub_assoc]
  exact add_le_add le_rfl (signed_gain y z (pred w f) he hy)

theorem cap [Nonempty A] (w : A → ℝ) (f : J → A → ℝ) (y : J → ℝ)
    {η : ℝ} (he : 0 < η) (he' : η ≤ 1/4)
    (hf : ∀ j a, 0 ≤ f j a ∧ f j a ≤ 1) :
    (∑ a, exp (update w f η y a)) ≤ ∑ a, exp (w a) :=
  exp_le w _ (hf _) (by positivity) (by linarith) _

#print axioms update_gain
end Scales.Double.VectorGrid
