import DGridCube
import DTable

/-! Freeze a common choice of shifts and retain exactly one letter per
grid cell. The resulting decoder ignores the root entry. -/
noncomputable section
namespace Scales.Double.VectorGrid
open Grid Real Finset Scales.Upper.CubeDefs
open scoped BigOperators Classical

variable {s q a : ℕ} {G C : Type} [AddCommGroup G]

theorem decoder (i : Cell s q) (label : G → C)
    (D : Nodes s q G × G → Fin a → ℝ) (hd : ∀ x j, 0 ≤ D x j ∧ D x j ≤ 1)
    (hs : ∀ x y, (∀ l, l ≠ i → label (pt l x) = label (pt l y)) → D x = D y) :
    ∃ d : (Cell s q → C) → Fin a → ℝ, (∀ w j, 0 ≤ d w j ∧ d w j ≤ 1) ∧
      ∀ x w, (∀ l, l ≠ i → w l = label (pt l x)) → d w = D x := by
  let valid := fun (w : Cell s q → C) (x : Nodes s q G × G) =>
    ∀ l, l ≠ i → w l = label (pt l x)
  let read := fun w => if h : ∃ x, valid w x then Classical.choose h else 0
  refine ⟨fun w => D (read w),fun w j => hd _ _,?_⟩
  intro x w hw
  have h : ∃ y, valid w y := ⟨x,hw⟩
  have hr : valid w (read w) := by
    unfold read
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  exact hs _ _ fun l hl => (hr _ hl).symm.trans (hw _ hl)

theorem freeze [Fintype G] (i : Cell s q) (F : G → Fin a → ℝ) (label : G → C)
    (D : Nodes s q G × G → Fin a → ℝ) (hd : ∀ x j, 0 ≤ D x j ∧ D x j ≤ 1)
    (hs : ∀ x y, (∀ l, l ≠ i → label (pt l x) = label (pt l y)) → D x = D y)
    {η : ℝ} (he : (𝔼 x, ‖F (pt i x) - D x‖) ≤ η) :
    ∃ (φ : G → Cell s q → C) (d : (Cell s q → C) → Fin a → ℝ),
      (∀ w j, 0 ≤ d w j ∧ d w j ≤ 1) ∧ (∀ x, φ x i = φ 0 i) ∧
      (𝔼 x, 𝔼 h : Fin s → G, ‖F x - d (fun l => φ (x + offset h (active i l)) l)‖) ≤ η := by
  have hb (h : Fin s → G) : (𝔼 z, 𝔼 x, ‖F x - D (sample i h z x)‖) ≤ η := by
    let f : Nodes s q G × G → ℝ := fun x => ‖F (pt i x) - D x‖
    have h₀ := Fintype.expect_equiv (sampleEquiv i h)
      (fun x => ‖F x.2 - D (sample i h x.1 x.2)‖) f (by
        intro x
        change _ = ‖F (pt i (sample i h x.1 x.2)) - _‖
        rw [pt_root]
        rfl)
    rw [← univ_product_univ,expect_product] at h₀
    exact h₀.le.trans he
  have hav := expect_le univ_nonempty (fun h _ => hb h)
  rw [expect_comm] at hav
  obtain ⟨z,_,hz⟩ := exists_le_of_expect_le univ_nonempty hav
  obtain ⟨d,hd',hr⟩ := decoder i label D hd hs
  let φ := fun x l => if l = i then label 0 else letters i z label x l
  refine ⟨φ,d,hd',fun _ => by simp [φ],?_⟩
  rw [expect_comm]
  apply le_trans _ hz
  refine expect_le_expect fun h _ => expect_le_expect fun x _ => ?_
  rw [hr (sample i h z x) _ (by
    intro l hl
    rw [pt_sample]
    simp only [φ,ite_eq_right hl,letters])]

#print axioms freeze
end Scales.Double.VectorGrid
