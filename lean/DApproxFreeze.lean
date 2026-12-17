import DApproxBlock
import DApproxError

/-! Selecting one shift box for a centered payoff while retaining the
whole root interval. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p


namespace Game

variable [Fact p.Prime] [Fintype A] [NeZero N]
  (G : Game p (n+1) A Y) (u : Utility Y)

def raw (N : ℕ) (y : Fin n → F) :=
  𝔼 x : Fin N, 𝔼 t, (G.test u x.val).eval (x.val:F) (Fin.cons t y)

def weightRow (y : Fin n → F) := 𝔼 t, G.weight (Fin.cons t y)

def frozen (C : Cover N v V) (y : Fin n → F) :=
  pair C fun x z => 𝔼 t, G.contribution u y x.val (z.val:F) t

def rowTest (N : ℕ) (O : ℝ) (y : Fin n → F) := G.raw u N y - G.weightRow y * O

def frozenTest (C : Cover N v V) (O : ℝ) (y : Fin n → F) :=
  G.frozen u C y - G.weightRow y * O

omit [Fintype A] in
theorem shift_expect (f : (Fin (n+1) → F) → ℝ) :
    (𝔼 y : Fin n → F, 𝔼 t, f (Fin.cons t y)) = 𝔼 h, f h := by
  rw [expect_comm,← expect_product',univ_product_univ]
  exact Fintype.expect_equiv (Fin.consEquiv (n:=n) (fun _ => F)) _ _ (fun _ => rfl)

omit [Fintype A] [NeZero N] in
theorem test_mean (O : ℝ) :
    (𝔼 y, G.rowTest u N O y) = G.score u N - G.mass * O := by
  have hr (y : Fin n → F) : G.raw u N y =
      𝔼 t, 𝔼 x : Fin N, (G.test u x.val).eval (x.val:F) (Fin.cons t y) := expect_comm _ _ _
  simp only [rowTest,hr,weightRow,expect_sub_distrib,← expect_mul,score,mass]
  rw [shift_expect (n:=n) (fun h => 𝔼 x : Fin N, (G.test u x.val).eval (x.val:F) h),
    shift_expect (n:=n) G.weight]

omit [Fintype A] in
theorem weightRow_bounds (y : Fin n → F) :
    0 ≤ G.weightRow y ∧ G.weightRow y ≤ 1 :=
  ⟨expect_nonneg (fun _ _ => (G.unit _).1),expect_le univ_nonempty (fun _ _ => (G.unit _).2)⟩

omit [Fintype A] in
theorem test_bound {O : ℝ} (ho : 0 ≤ O) (ho' : O ≤ 1) (y : Fin n → F) :
    |G.rowTest u N O y| ≤ 1 := by
  have hl : 0 ≤ G.raw u N y :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => (Table.eval_bounds _ _ _).1
  have hu : G.raw u N y ≤ 1 :=
    expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ => (Table.eval_bounds _ _ _).2
  obtain ⟨h1,h2⟩ := G.weightRow_bounds y
  rw [rowTest,abs_le]
  constructor
  · linarith [mul_le_of_le_one_right h1 ho']
  · exact (sub_le_self _ (mul_nonneg h1 ho)).trans hu

omit [Fintype A] [NeZero N] in
theorem frozen_lower (C : Cover N v V) {O : ℝ} (ho : O ≤ 1) (y : Fin n → F) :
    -1 ≤ G.frozenTest u C O y := by
  have hl : 0 ≤ G.frozen u C y := by
    unfold frozen pair combine
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => ((G.test u _).unit _ _).1
  obtain ⟨h1,h2⟩ := G.weightRow_bounds y
  unfold frozenTest
  linarith [mul_le_of_le_one_right h1 ho]

variable {M α R O : ℝ}

theorem cut_frozen (C : Cover N v V) (hV : 0 < V) (hVW : V ≤ W)
    (hN : N ≤ p) (hp : (p:ℝ) ≤ R*N) (hR : 1 ≤ R) (ho : O ≤ 1)
    (hM : 1 ≤ M) (hα : 0 < α) (hα' : α ≤ 1/4)
    (hc : log (Fintype.card (Vertex n → A)) ≤ M) (hW : 100 * exp M / α ≤ W)
    (y : Fin n → F) :
    cut (Entropy.spectrum (C:=fun _ => A) G.P.moving G.P.right M α)
      (G.rowTest u N O) v W y ≤ G.frozenTest u C O y + (2*R*α + 2*α) := by
  unfold cut
  split
  next harc =>
    rw [rowTest,frozenTest,sub_add_eq_add_sub]
    apply (sub_le_sub · le_rfl)
    unfold raw frozen
    rw [← pair_left C hV]
    apply le_trans _ (add_le_add le_rfl (pair_distance G.P y C hV hVW hN hp
      hM hα hα' hc hW harc))
    rw [← pair_add]
    apply pair_mono
    intro i j k
    let x := C.equiv ⟨i,j⟩
    let z := C.equiv ⟨i,k⟩
    have h := (G.test u x.val).replace_point y (w:=fun _ => 1)
      (fun _ => by norm_num) (x.val:F) (z.val:F)
    simp only [one_mul] at h
    exact h
  next _ =>
    exact (G.frozen_lower u C ho y).trans (le_add_of_nonneg_right (by positivity))

end Game
end Scales.Double.Approx
