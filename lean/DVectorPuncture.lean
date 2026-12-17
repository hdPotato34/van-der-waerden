import DVectorGrid

/-! Sharp version of the punctured cube lemma. Split the non-root cells by
their active vertex, storing each rounded value only once. -/
noncomputable section
namespace Scales.Double.VectorGrid
open Grid Real Finset Scales.Upper.CubeDefs
open scoped BigOperators Classical

variable {s q a : ℕ} {G U : Type} [AddCommGroup G] [AddCommGroup U]
  [Fintype G] [Fintype U] {B : Fin s → Type} [∀ i, Fintype (B i)] {M η : ℝ}

abbrev Punctured (s : ℕ) := {ω : Vertex s // ω ≠ origin s}
abbrev Others (i : Cell s q) := {l : Cell s q // l ≠ i}

def address (i : Cell s q) (l : Others i) : Punctured s :=
  ⟨active i l.val,active_ne i l.val l.property⟩

abbrev Fibre (i : Cell s q) (ω : Punctured s) := {l : Others i // address i l = ω}
abbrev Pack (i : Cell s q) (a : ℕ) (η : ℝ) (ω : Punctured s) := Fibre i ω → Label a η

theorem fibre_sum (i : Cell s q) :
    ∑ ω, Fintype.card (Fibre i ω) ≤ q^s := by
  rw [← Fintype.card_sigma]
  apply le_trans (Fintype.card_congr (Equiv.sigmaFiberEquiv (address i))).le
  apply le_trans (Fintype.card_le_of_injective (fun l : Others i => l.val) Subtype.val_injective)
  simp [Cell]

theorem pack_size (i : Cell s q) (a : ℕ) (he : 0 < η) (he' : η ≤ 1/4) :
    ∑ ω, log (Fintype.card (Pack i a η ω)) ≤ (q:ℝ)^s * a * log (8/η) := by
  have hsize (ω : Punctured s) : log (Fintype.card (Pack i a η ω)) =
      Fintype.card (Fibre i ω) * log (Fintype.card (Label a η)) := by
    unfold Pack
    rw [Fintype.card_fun,Nat.cast_pow,log_pow]
  simp only [hsize,← sum_mul,← Nat.cast_sum]
  rw [mul_assoc]
  exact mul_le_mul (by exact_mod_cast fibre_sum i) (label_size a he he')
    (log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card (Label a η) from Fintype.card_pos))) (by positivity)

def unpack (i : Cell s q) (root : Label a η) (w : ∀ ω, Pack i a η ω)
    (l : Cell s q) : Label a η :=
  if h : l ≠ i then w (address i ⟨l,h⟩) ⟨⟨l,h⟩,rfl⟩ else root

theorem punctured (hs : 1 ≤ s) (ha : 1 ≤ a) (hm : 1 ≤ M) (he : 0 < η) (he' : η ≤ 1/4)
    (Y : ∀ i, G → U → B i) (v : Fin s → G → U)
    (hy : ∀ i x u z, Y i (x+z) (u+v i z) = Y i x u)
    (hb : ∑ i, log (Fintype.card (B i)) ≤ M)
    (T : (∀ i, B i) → Fin a → ℝ) (hT : ∀ w j, 0 ≤ T w j ∧ T w j ≤ 1) :
    ∃ (C : Punctured s → Type) (_ : ∀ ω, Fintype (C ω))
      (φ : ∀ ω, G → C ω) (D : (∀ ω, C ω) → Fin a → ℝ),
      (∑ ω, log (Fintype.card (C ω))) ≤ (⌈8*M/η^2⌉₊:ℝ)^s * a * log (8/η) ∧
      (∀ w j, 0 ≤ D w j ∧ D w j ≤ 1) ∧
      (𝔼 x, 𝔼 h : Fin s → G,
        ‖target Y T x - D (fun ω => φ ω (x + offset h ω.val))‖) ≤ η := by
  obtain ⟨i,φ,d,hd,hφ,havg⟩ := grid hs ha hm he he' Y v hy hb T hT
  let ψ : ∀ ω, G → Pack i a η ω := fun _ x l => φ x l.val.val
  refine ⟨Pack i a η,fun _ => inferInstance,ψ,fun w => d (unpack i (φ 0 i) w),
    pack_size i a he he',fun _ _ => hd _ _,?_⟩
  apply le_trans _ havg
  refine expect_le_expect fun x _ => expect_le_expect fun h _ => le_of_eq ?_
  have heq : unpack i (φ 0 i) (fun ω => ψ ω (x + offset h ω.val)) =
      fun l => φ (x + offset h (active i l)) l := by
    funext l
    by_cases hl : l ≠ i
    · unfold unpack
      rw [dite_eq_left hl]
      rfl
    · have : l = i := of_not_not hl
      subst l
      simpa only [unpack,ne_eq,not_true_eq_false,dite_false] using (hφ (x+offset h (active i i))).symm
  exact congrArg (fun w => ‖target Y T x - d w‖) heq

#print axioms punctured
end Scales.Double.VectorGrid
