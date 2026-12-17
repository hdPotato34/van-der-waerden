import DInitialWidth
import DInitialRank

/-! With no parameter axes there is just one list to approximate. -/
noncomputable section
namespace Scales.Double.Initial
open Scales.Upper Transfer Transport Delete Finset Real Entropy
open scoped Classical BigOperators

variable {p C : ℕ} [Fact p.Prime] {M α X : ℝ} {A : Type} [Fintype A]
local notation "F" => ZMod p

theorem spectral_zero (P : Table p (0+1) A) (hα : 0 ≤ α)
    (hc : log (Fintype.card (Vertex 0 → A)) ≤ M)
    (hx : ((rankBound M α:ℝ)+5)^2 ≤ X) (hp : X ≤ log p) :
    Order.BoxPayoff (spectrum (C := fun _ => A) P.moving P.right M α) α X := by
  let Λ := spectrum (C := fun _ => A) P.moving P.right M α
  obtain ⟨W,hw,hw',hsize⟩ := width_zero hx hp
  let _ : NeZero W := ⟨hw.ne'⟩
  have hr : DimLE (Λ 0) (rankBound M α) :=
    single_bound (C := fun _ => A) P.moving P.right hc _
  obtain ⟨v,hv,hv',ha⟩ := linear_arc hr hw
  intro g _
  refine ⟨0,v,W,inferInstance,hv,(Nat.mul_le_mul_right W hv').trans hsize,hw',?_⟩
  have he (i : Fin 0 → ZMod W) : Order.cut Λ g v W (Order.point 0 v i) = g 0 := by
    rw [Subsingleton.elim (Order.point (0 : Fin 0 → F) v i) 0,Order.cut,ite_eq_left ha]
  have hg : (𝔼 x, g x) = g 0 := by
    calc
      _ = 𝔼 _x : Fin 0 → F, g 0 := expect_congr rfl fun x _ =>
        congrArg g (Subsingleton.elim x 0)
      _ = _ := Fintype.expect_const _
  change (𝔼 x, g x) ≤ (𝔼 i : Fin 0 → ZMod W, Order.cut Λ g v W (Order.point 0 v i)) + α
  simp only [he,hg,Fintype.expect_const]
  exact le_add_of_nonneg_right hα

theorem spectral_zero_cost (P : Table p (0+1) A) (hC : 8 ≤ C)
    (hM : 2 ≤ M) (hα : 0 < α) (hαM : 1/α ≤ M)
    (hc : log (Fintype.card (Vertex 0 → A)) ≤ M) (hp : Order.cost C 0 M ≤ log p) :
    Order.BoxPayoff (spectrum (C := fun _ => A) P.moving P.right M α) α (Order.cost C 0 M) := by
  apply spectral_zero P hα.le hc _ hp
  apply (pow_le_pow_left₀ (by positivity) (rank_polynomial hM hα hαM) 2).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (le_trans (by decide : 100*2 ≤ (0+2)^8)
    (Nat.pow_le_pow_right (by decide) hC))

#print axioms spectral_zero_cost
end Scales.Double.Initial
