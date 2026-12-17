import CubeBridge

/-! Variational approximation of the two signed coordinates of a complex test. -/
noncomputable section
namespace Scales.Upper.Joint
open Finset CubeBridge Dualize
open scoped BigOperators ComplexConjugate

variable {p s : ℕ} [Fact p.Prime] {K ε : ℝ}
local notation "F" => ZMod p

def Test (s : ℕ) (K : ℝ) (T : F → ℂ) : Prop :=
  (∀ x, ‖T x‖ ≤ 1) ∧
    ∀ f : F → ℂ, ‖𝔼 x, f x * conj (T x)‖ ≤ K * Progression.gowers s f

def part (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

theorem part_le (b : Bool) (z : ℂ) : |part b z| ≤ ‖z‖ := by
  cases b
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

theorem pair_le {T : F → ℂ} (ht : Test s K T) (hk : 1 ≤ K)
    (b : Bool) (g : F → ℝ) :
    (𝔼 x, g x * (part b (T x)/K)) ≤ Progression.gowers s (fun x => (g x:ℂ)) := by
  let f := fun x => (g x:ℂ)
  let z := 𝔼 x, f x * conj (T x)
  have he : |𝔼 x, g x * part b (T x)| = |part b z| := by
    cases b
    · simp [part,z,f,Complex.re_expect]
    · simp [part,z,f,Complex.im_expect,expect_neg_distrib]
  simp only [← mul_div_assoc, ← expect_div]
  rw [div_le_iff₀ (by linarith : 0 < K),mul_comm (Progression.gowers _ _)]
  exact (le_abs_self _).trans ((le_of_eq he).trans ((part_le b z).trans (ht.2 f)))

theorem coordinate {T : F → ℂ} (ht : Test s K T) (hk : 1 ≤ K) (hs : 2 ≤ s)
    (he : 0 < ε) (b : Bool) :
    ∃ g : F → ℝ, (∀ x, |g x| ≤ 1) ∧
      (𝔼 x, |part b (T x)/K - multiplier s ε * dual s g x|) ≤ ε/2 := by
  let V := fun x => part b (T x)/K
  obtain ⟨g,hg,hr⟩ := variational s (multiplier s ε) V
  refine ⟨g,hg,hr.trans ?_⟩
  let f := fun x => (g x:ℂ)
  have hm : 0 ≤ Progression.moment s f := by
    obtain _ | n := s
    · omega
    exact Progression.moment_nonneg n f
  have hb : (𝔼 x, g x * V x) ≤ Progression.gowers s f := pair_le ht hk b g
  by_cases h : Progression.gowers s f ≤ ε/2
  · exact (sub_le_self _ (mul_nonneg (by unfold multiplier; positivity) hm)).trans (hb.trans h)
  have hq : 1 ≤ 2/(ε/2) * Progression.gowers s f := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < ε/2)]
    linarith only [h, he]
  have hp := one_le_pow₀ hq (n := 2^s)
  rw [mul_pow, Progression.gowers, Real.rpow_inv_natCast_pow hm (by positivity)] at hp
  have hu : (𝔼 x, g x * V x) ≤ 1 := by
    rw [← Fintype.expect_const (ι := F) (1 : ℝ)]
    apply expect_le_expect
    intro x _
    apply (le_abs_self _).trans
    unfold V
    rw [abs_mul,abs_div,abs_of_pos (by linarith : 0 < K)]
    apply (mul_le_of_le_one_left (by positivity) (hg x)).trans
    exact (div_le_one (by linarith : 0 < K)).mpr (((part_le b _).trans (ht.1 x)).trans hk)
  change 1 ≤ multiplier s ε * energy s g at hp
  linarith only [hp, hu, he]

/-- Radial clipping keeps the reconstructed complex approximation one-bounded. -/
def clip (w : ℂ) : ℂ := if ‖w‖ ≤ 1 then w else (‖w‖ : ℂ)⁻¹ * w

theorem clip_le (w : ℂ) : ‖clip w‖ ≤ 1 := by
  unfold clip
  split
  · assumption
  · rename_i h
    have hw : 0 < ‖w‖ := by linarith
    rw [norm_mul,norm_inv,Complex.norm_of_nonneg hw.le,inv_mul_cancel₀ hw.ne']

theorem clip_error {z : ℂ} (hz : ‖z‖ ≤ 1) (w : ℂ) : ‖z-clip w‖ ≤ 2*‖z-w‖ := by
  have hw : ‖w-clip w‖ ≤ ‖z-w‖ := by
    unfold clip
    split
    · rw [sub_self,norm_zero]; exact norm_nonneg _
    · rename_i h
      have hw : 0 < ‖w‖ := by linarith
      have hi : 0 ≤ 1 - ‖w‖⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
      rw [← one_sub_mul, norm_mul, ← Complex.ofReal_inv, ← Complex.ofReal_one,
        ← Complex.ofReal_sub,Complex.norm_of_nonneg hi,sub_mul,one_mul,inv_mul_cancel₀ hw.ne']
      linarith only [hz,norm_sub_norm_le w z,norm_sub_rev w z]
  have h := dist_triangle z w (clip w)
  simp only [dist_eq_norm] at h
  exact h.trans (by linarith only [hw])

def combine (K a b : ℝ) : ℂ := clip ⟨K*a,K*b⟩

theorem combine_error (hk : 0 < K) {z : ℂ} (hz : ‖z‖ ≤ 1) (a b : ℝ) :
    ‖z-combine K a b‖ ≤ 2*K*(|part false z/K-a|+|part true z/K-b|) := by
  apply (clip_error hz ⟨K*a,K*b⟩).trans
  apply (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) (by norm_num : (0:ℝ) ≤ 2)).trans
  change 2 * (|z.re-K*a|+|z.im-K*b|) ≤ 2*K*(|z.re/K-a|+|z.im/K-b|)
  have hm (u v : ℝ) : |u-K*v| = K*|u/K-v| := by
    rw [show u-K*v = K*(u/K-v) by rw [mul_sub,mul_div_cancel₀ _ hk.ne'], abs_mul, abs_of_pos hk]
  rw [hm z.re a,hm z.im b,mul_assoc (2:ℝ) K,mul_add K]

#print axioms coordinate
#print axioms combine_error
end Scales.Upper.Joint
