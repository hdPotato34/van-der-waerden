import DApproxGlue

/-! Centering the spectral test at an explicit threshold gives the
partition comparison without any attainment or compactness assumption. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

namespace Game

variable [Fact p.Prime] [NeZero N] {M R O α L δ : ℝ}

theorem threshold {n : ℕ} (G : Game p n A Y) (u : Utility Y)
    (N : ℕ) [NeZero N] (hR : 1 ≤ R) (hL : L ≤ log N)
    (h : ¬ G.Result u N L (1/R)) :
    ∃ O : ℝ, 0 ≤ O ∧ O ≤ 1 ∧ G.score u N - G.mass*O = 1/R ∧
      ∀ a : Fin N → Y, Partitioned N L a → u.mean a < O := by
  have hm : 0 ≤ G.mass := expect_nonneg (fun _ _ => (G.unit _).1)
  have hs : 1/R < G.score u N := by
    by_contra! hh
    let y := G.output 0 0
    have h₀ : 0 ≤ u.mean (fun _ : Fin N => y) := expect_nonneg fun _ _ => (u.unit _ _).1
    exact h ⟨_,Partitioned.const (NeZero.pos _) hL y,
      hh.trans (le_add_of_nonneg_left (mul_nonneg hm h₀))⟩
  have hb := (G.bounds u N).2
  have hm' : 0 < G.mass := (show 0 < 1/R by positivity).trans_le (hs.le.trans hb)
  let O := (G.score u N-1/R)/G.mass
  have he : G.mass * O = G.score u N-1/R := by unfold O; field_simp
  refine ⟨O,div_nonneg (sub_nonneg.mpr hs.le) hm,
    (div_le_iff₀ hm').mpr (by rw [one_mul]; exact (sub_le_self _ (by positivity)).trans hb),
    by linarith,?_⟩
  intro a ha
  by_contra! ho
  apply h
  refine ⟨a,ha,?_⟩
  linarith [mul_le_mul_of_nonneg_left ho hm]

variable [Fintype A] (G : Game p (n+1) A Y) (u : Utility Y)

def wins {R : ℝ} (N : ℕ) (M α O : ℝ) (o : Fin n → F) (v W : ℕ) [NeZero W] :=
  1/R ≤ (𝔼 i : Fin n → ZMod W,
    cut (Entropy.spectrum (C:=fun _ => A) G.P.moving G.P.right M α)
      (G.rowTest u N O) v W (point o v i)) + α

theorem frozen_lower_box [NeZero W] (C : Cover N v V) (o : Fin n → F)
    (hw : G.wins (R:=R) u N M α O o v W)
    (hV : 0 < V) (hVW : V ≤ W) (hN : N ≤ p) (hp : (p:ℝ) ≤ R*N)
    (hR : 1 ≤ R) (ho : O ≤ 1) (hM : 1 ≤ M) (hα : 0 < α) (hα' : α ≤ 1/4)
    (hc : log (Fintype.card (Vertex n → A)) ≤ M) (hW : 100 * exp M / α ≤ W)
    (hδ : δ + (2*R*α+2*α) + α < 1/R) :
    G.boxMass o v W * O + δ < 𝔼 i : Fin n → ZMod W, G.frozen u C (point o v i) := by
  have h := expect_le_expect (s := (univ : Finset (Fin n → ZMod W))) (fun i _ =>
    G.cut_frozen u C hV hVW hN hp hR ho hM hα hα' hc hW (point o v i))
  unfold frozenTest at h
  rw [expect_add_distrib,Fintype.expect_const,expect_sub_distrib,← expect_mul,mass_swap] at h
  unfold wins at hw
  have h' := hw.trans (add_le_add h le_rfl)
  linarith only [h',hδ]

omit [Fintype A] [NeZero N] in
theorem no_better [NeZero W] (C : Cover N v V) (o : Fin n → F)
    (hl : G.boxMass o v W * O + δ < 𝔼 i : Fin n → ZMod W, G.frozen u C (point o v i))
    {a : Fin N → Y} (ha : u.mean a < O)
    (hu : (𝔼 i : Fin n → ZMod W, G.frozen u C (point o v i)) ≤
      G.boxMass o v W * u.mean a + δ) : False := by
  have hn : 0 ≤ G.boxMass o v W := expect_nonneg fun t _ => G.coeff_nonneg o v W t
  exact lt_irrefl _ (hl.trans_le (hu.trans (add_le_add (mul_le_mul_of_nonneg_left ha.le hn) le_rfl)))

end Game
end Scales.Double.Approx
