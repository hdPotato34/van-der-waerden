import DEntReplace

/-! Single-box formulation of the partition input.
The order descent only needs one box preserving a real payoff,
with penalties for inputs at which phase control fails. -/
noncomputable section
namespace Scales.Double.Order
open Scales.Upper Real Finset
open scoped BigOperators Classical

variable {p n : ℕ} [Fact p.Prime] {A : Type} [Fintype A]
local notation "F" => ZMod p

def cost (C n : ℕ) (B : ℝ) := B ^ ((n+2)^C)

def point {p n W : ℕ} [NeZero W] (o : Fin n → ZMod p) (v : ℕ)
    (i : Fin n → ZMod W) : Fin n → ZMod p :=
  fun j => o j + (v:ZMod p)*((i j).val : ZMod p)

def cut (Λ : (Fin n → F) → Finset F) (g : (Fin n → F) → ℝ)
    (v W : ℕ) (y : Fin n → F) : ℝ :=
  if LocalAffine.Arc (Λ y) (1/(W:ℝ)^2) (v:F) then g y else -1

def BoxPayoff (Λ : (Fin n → F) → Finset F) (α H : ℝ) : Prop :=
  ∀ g : (Fin n → F) → ℝ, (∀ y, |g y| ≤ 1) →
    ∃ (o : Fin n → F) (v W : ℕ) (_ : NeZero W), 0 < v ∧ v*W ≤ p ∧
      log p / H ≤ log W ∧
      (𝔼 y, g y) ≤ (𝔼 i : Fin n → ZMod W, cut Λ g v W (point o v i)) + α

/-- The only partition hypothesis needed for the positive-score route. -/
def Spectral (C : ℕ) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (A : Type) [Fintype A]
    (P : Table p (n+1) A) (M α : ℝ),
    2 ≤ M → 0 < α → α ≤ 1/4 → 1/α ≤ M →
    log (Fintype.card (Vertex n → A)) ≤ M →
    cost C n M ≤ log p →
    BoxPayoff (Entropy.spectrum (C := fun _ => A) P.moving P.right M α)
      α (cost C n M)

def row (P : Table p (n+1) A) (w : F → ℝ) (y : Fin n → F) :=
  𝔼 x, 𝔼 t, w x * P.eval x (Fin.cons t y)

def replaced (P : Table p (n+1) A) (w : F → ℝ) (v W : ℕ) [NeZero W]
    (y : Fin n → F) (z : F) (i : Fin W) (t : F) :=
  w (z+(v:F)*(i.val:F)) * P.frozen y (z+(v:F)*(i.val:F)) z t

def boxScore (P : Table p (n+1) A) (w : F → ℝ) (o : Fin n → F)
    (v W : ℕ) [NeZero W] (z t : F) :=
  𝔼 i : Fin n → ZMod W, 𝔼 j : Fin W, replaced P w v W (point o v i) z j t

omit [Fintype A] in
lemma mean_unit {X : Type} [Fintype X] [Nonempty X] {f : X → ℝ}
    (hf : ∀ x, |f x| ≤ 1) : |𝔼 x, f x| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (RCLike.norm_expect_le (K := ℝ)).trans
    (expect_le univ_nonempty (fun x _ => by rw [Real.norm_eq_abs]; exact hf x))

omit [Fintype A] in
lemma score_rows (P : Table p (n+1) A) (w : F → ℝ) :
    P.score w = 𝔼 y, row P w y := by
  let e := (Equiv.prodComm (Fin n → F) F).trans (Fin.consEquiv (n:=n) (fun _ => F))
  have h := Fintype.expect_equiv e
    (fun a => 𝔼 x, w x * P.eval x (Fin.cons a.2 a.1))
    (fun h => 𝔼 x, w x * P.eval x h) (fun _ => rfl)
  rw [← univ_product_univ, expect_product] at h
  rw [Table.score, ← h]
  exact expect_congr rfl (fun y _ => expect_comm _ _ _)

omit [Fintype A] in
lemma row_unit (P : Table p (n+1) A) {w : F → ℝ} (hw : ∀ x, |w x| ≤ 1)
    (y : Fin n → F) : |row P w y| ≤ 1 := by
  apply mean_unit
  intro x
  apply mean_unit
  intro t
  rw [abs_mul, abs_of_nonneg (P.eval_bounds _ _).1]
  exact (mul_le_of_le_one_left (P.eval_bounds _ _).1 (hw _)).trans (P.eval_bounds _ _).2

lemma cut_row (P : Table p (n+1) A) (y : Fin n → F) {w : F → ℝ}
    {v W : ℕ} [NeZero W] {M α : ℝ} (hM : 1 ≤ M) (hα : 0 < α) (hα' : α ≤ 1/4)
    (hc : log (Fintype.card (Vertex n → A)) ≤ M) (hw : ∀ x, |w x| ≤ 1)
    (hW : 100 * exp M / α ≤ W) :
    cut (Entropy.spectrum (C := fun _ => A) P.moving P.right M α) (row P w) v W y ≤
      (𝔼 z, 𝔼 i, 𝔼 t, replaced P w v W y z i t) + 4*α := by
  unfold cut
  split
  · exact P.replace_row y hM hα hα' hc hw hW (by assumption) (by omega)
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    have hu : |𝔼 z, 𝔼 i, 𝔼 t, replaced P w v W y z i t| ≤ 1 := by
      apply mean_unit
      intro z
      apply mean_unit
      intro i
      apply mean_unit
      intro t
      unfold replaced
      have ht : 0 ≤ P.frozen y (z+(v:F)*(i.val:F)) z t ∧
          P.frozen y (z+(v:F)*(i.val:F)) z t ≤ 1 := P.unit _ _
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left ht.1 (hw _)).trans ht.2
    exact (abs_le.mp hu).1


omit [Fintype A] in
lemma select_zt (P : Table p (n+1) A) (w : F → ℝ) (o : Fin n → F)
    (v W : ℕ) [NeZero W] :
    ∃ z t : F,
      (𝔼 i : Fin n → ZMod W, 𝔼 z, 𝔼 j, 𝔼 t, replaced P w v W (point o v i) z j t)
      ≤ boxScore P w o v W z t := by
  let a (i : Fin n → ZMod W) (z : F) (j : Fin W) (t : F) :=
    replaced P w v W (point o v i) z j t
  have hz (z : F) :
      (𝔼 i, 𝔼 j, 𝔼 t, a i z j t) = 𝔼 t, boxScore P w o v W z t := by
    conv => rhs; unfold boxScore; rw [expect_comm]
    exact expect_congr rfl (fun i _ => expect_comm _ _ _)
  have he : (𝔼 i, 𝔼 z, 𝔼 j, 𝔼 t, a i z j t) = 𝔼 z, 𝔼 i, 𝔼 j, 𝔼 t, a i z j t := expect_comm _ _ _
  change ∃ z t, (𝔼 i, 𝔼 z, 𝔼 j, 𝔼 t, a i z j t) ≤ boxScore P w o v W z t
  rw [he]
  simp_rw [hz]
  obtain ⟨z,_,h⟩ := exists_le_of_le_expect (s := univ) (f := fun z => 𝔼 t, boxScore P w o v W z t)
      univ_nonempty le_rfl
  obtain ⟨t,_,ht⟩ := exists_le_of_le_expect univ_nonempty h
  exact ⟨z,t,ht⟩

theorem select_box (P : Table p (n+1) A) {w : F → ℝ}
    {C : ℕ} (hs : Spectral C) {M α : ℝ} (hM : 2 ≤ M) (hα : 0 < α)
    (hα' : α ≤ 1/4) (hαM : 1/α ≤ M)
    (hc : log (Fintype.card (Vertex n → A)) ≤ M) (hw : ∀ x, |w x| ≤ 1)
    (hsize : cost C n M ≤ log p)
    (hwide : log (100 * exp M / α) ≤ log p / cost C n M) :
    ∃ (o : Fin n → F) (v W : ℕ) (_ : NeZero W) (z t : F), 0 < v ∧ v*W ≤ p ∧
      log p / cost C n M ≤ log W ∧ P.score w ≤ boxScore P w o v W z t + 5*α := by
  obtain ⟨o,v,W,hW,hv,hvp,hlog,hacc⟩ :=
    hs p n A P M α hM hα hα' hαM hc hsize (row P w) (row_unit P hw)
  have hWpos : 0 < W := NeZero.pos W
  have hW' : 100 * exp M / α ≤ W :=
    (log_le_log_iff (by positivity) (by positivity)).mp (hwide.trans hlog)
  have hb := expect_le_expect (s := (univ : Finset (Fin n → ZMod W)))
    (fun i _ => cut_row (v := v) P (point o v i) (by linarith : 1 ≤ M) hα hα' hc hw hW')
  rw [expect_add_distrib, Fintype.expect_const] at hb
  obtain ⟨z,t,hzt⟩ := select_zt P w o v W
  refine ⟨o,v,W,hW,z,t,hv,hvp,hlog,?_⟩
  rw [score_rows]
  exact hacc.trans ((add_le_add (hb.trans (add_le_add hzt le_rfl)) le_rfl).trans (by linarith))

#print axioms cut_row
#print axioms select_box
end Scales.Double.Order
