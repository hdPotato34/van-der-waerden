import DVectorGrid

/-! The same cube with a uniform alphabet at every vertex. Only the
component of the letter indexed by a cell is used at its active vertex. -/
noncomputable section
namespace Scales.Double.VectorGrid
open Grid Real Finset Scales.Upper.CubeDefs
open scoped BigOperators Classical

variable {s q p a : ℕ} {U : Type} [AddCommGroup U] [Fintype U]
  {B : Fin s → Type} [∀ i, Fintype (B i)] {M η : ℝ}

def output {A Y : Type} (P : Table p s A) (D : (Vertex s → A) → (Vertex s → A) → Y)
    (x : ZMod p) (h : Fin s → ZMod p) :=
  D (fun ω => P.phi ω (x+offset h ω)) (fun ω => P.psi ω (offset h ω))

theorem alphabet (s q a : ℕ) (he : 0 < η) (he' : η ≤ 1/4) :
    log (Fintype.card (Cell s q → Label a η)) ≤ (q:ℝ)^s * a * log (8/η) := by
  rw [Fintype.card_fun,Nat.cast_pow,log_pow,mul_assoc]
  have h : (Fintype.card (Cell s q):ℝ) = (q:ℝ)^s := by simp [Cell]
  rw [h]
  exact mul_le_mul_of_nonneg_left (label_size a he he') (by positivity)

theorem uniform [NeZero p] (hs : 1 ≤ s) (ha : 1 ≤ a)
    (hm : 1 ≤ M) (he : 0 < η) (he' : η ≤ 1/4)
    (Y : ∀ i, ZMod p → U → B i) (v : Fin s → ZMod p → U)
    (hy : ∀ i x u z, Y i (x+z) (u+v i z) = Y i x u)
    (hb : ∑ i, log (Fintype.card (B i)) ≤ M)
    (T : (∀ i, B i) → Fin a → ℝ) (hT : ∀ w j, 0 ≤ T w j ∧ T w j ≤ 1) :
    ∃ (A : Type) (_ : Fintype A) (P : Table p s A)
      (D : (Vertex s → A) → (Vertex s → A) → Fin a → ℝ),
      log (Fintype.card A) ≤ (side M η:ℝ)^s * a * log (8/η) ∧
      (∀ b c j, 0 ≤ D b c j ∧ D b c j ≤ 1) ∧
      (𝔼 x, 𝔼 h, ‖target Y T x - output P D x h‖) ≤ η := by
  obtain ⟨i,φ,d,hd,hφ,havg⟩ := grid hs ha hm he he' Y v hy hb T hT
  let A := Cell s (side M η) → Label a η
  let D := fun (b _c : Vertex s → A) => d (fun l => b (active i l) l)
  let P : Table p s A := {
    phi := fun ω x => if ω = origin s then φ 0 else φ x
    psi := fun _ _ => φ 0
    phi0 := by simp
    psi0 := fun _ => rfl
    test := fun b c => D b c ⟨0,ha⟩
    unit := fun _ _ => hd _ _ }
  refine ⟨A,inferInstance,P,D,alphabet _ _ _ he he',fun _ _ _ => hd _ _,?_⟩
  have hf (x : ZMod p) (h : Fin s → ZMod p) :
      output P D x h = d (fun l => φ (x + offset h (active i l)) l) := by
    apply congrArg d
    funext l
    by_cases hl : l = i
    · subst l
      simp only [P]
      split
      · exact (hφ _).symm
      · rfl
    · simp only [P,ite_eq_right (show active i l ≠ origin s from active_ne i l hl)]
  simpa only [hf] using! havg

#print axioms uniform
end Scales.Double.VectorGrid
