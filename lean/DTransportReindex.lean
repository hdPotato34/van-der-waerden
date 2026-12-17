import DTransportPath
import Mathlib.Data.Fintype.Sum

/-!
Turn bounded sums over numerical values into rows on arbitrary enumerations
of the input packets. No injectivity or nonemptiness of these lists is needed.
-/

noncomputable section
namespace Scales.Double.Transport
open Finset
open scoped Classical

variable {I A G : Type} [Fintype A] [AddCommGroup G]

def pick (f : I → A) (i : I) (a : A) : ℤ := if a = f i then 1 else 0

theorem rows_pick (f : I → A) : Rows (pick f) 1 := by
  intro i
  rw [sum_eq_single (f i)]
  · simp [pick]
  · intro j _ hj
    simp [pick, hj]
  · simp

theorem mv_pick (f : I → A) (v : A → G) : mv (pick f) v = v ∘ f := by
  funext i
  simp [mv, pick, ite_smul]

theorem reindex {s : Finset G} {v : A → G} {b : ℝ} {c : G → ℤ}
    (h : ∀ x ∈ s, ∃ a, v a = x) (hc : ∑ x ∈ s, |(c x : ℝ)| ≤ b) :
    ∃ w : A → ℤ, (∑ a, |(w a : ℝ)|) ≤ b ∧ ∑ a, w a • v a = ∑ x ∈ s, c x • x := by
  choose f hf using fun x : s => h x.1 x.2
  let M : Unit → s → ℤ := fun _ x => c x
  have hM : Rows M b := by
    intro _
    change ∑ x : s, |(c x : ℝ)| ≤ b
    exact (sum_attach s (fun x => |(c x : ℝ)|)).le.trans hc
  refine ⟨mm M (pick f) (), ?_, ?_⟩
  · simpa only [mul_one] using (hM.mul (rows_pick f) zero_le_one) ()
  · change mv (mm M (pick f)) v () = _
    rw [mm_mv, mv_pick]
    simp only [mv, Function.comp_apply, hf, M]
    exact sum_attach s (fun x => c x • x)

theorem split_rows {D : Type} [Fintype D] {b : ℝ} {P : I → A ⊕ D → ℤ}
    (h : Rows P b) : Rows (fun i a => P i (.inl a)) b ∧ Rows (fun i d => P i (.inr d)) b := by
  have hs := fun i => h i
  simp only [Fintype.sum_sum_type] at hs
  exact ⟨fun i => (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)).trans (hs i),
    fun i => (le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _)).trans (hs i)⟩

theorem split_mv {D : Type} [Fintype D] (P : I → A ⊕ D → ℤ) (x : A → G) (y : D → G) :
    mv P (Sum.elim x y) =
      mv (fun i a => P i (.inl a)) x + mv (fun i d => P i (.inr d)) y := by
  funext i
  simp [mv, Fintype.sum_sum_type]

end Scales.Double.Transport
