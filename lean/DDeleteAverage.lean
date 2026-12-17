import DDeleteCount

/-! Averaging over cells by re-rooting a uniform finite experiment. -/
noncomputable section
namespace Scales.Double.Delete
open Finset
open scoped Classical

variable {X I C Ω G : Type} [AddCommGroup G] [DecidableEq G]
  [Fintype C] [DecidableEq C]

theorem failed_reindex (A : X → Finset G) {g g' : C → X} (π : Equiv.Perm C)
    (h : ∀ b, g b = g' (π b)) (c : C) :
    Failed A g c ↔ Failed A g' (π c) := by
  have ho : others A g c = others A g' (π c) := by
    ext x
    simp only [others,mem_biUnion,mem_erase,mem_univ,and_true]
    constructor
    · rintro ⟨b,hb,hx⟩
      exact ⟨π b,π.injective.ne hb,h b ▸ hx⟩
    · rintro ⟨b,hb,hx⟩
      obtain ⟨a,rfl⟩ := π.surjective b
      exact ⟨a,fun e => hb (congrArg _ e),by rwa [h]⟩
  unfold Failed
  rw [ho,h]

/-- The sample is a uniform input and independent auxiliary data.
Changing the distinguished cell merely permutes the full sample space. -/
structure Rooted (g : X × Ω → C → X) (o : C) : Prop where
  root : ∀ w, g w o = w.1
  reroot : ∀ c, ∃ (e : Equiv.Perm (X × Ω)) (π : Equiv.Perm C),
    π c = o ∧ ∀ w b, g w b = g (e w) (π b)

variable [Fintype X] [DecidableEq X] [Fintype Ω]

theorem marks_sum (A : X → Finset G) {g : X × Ω → C → X} {o : C}
    (h : Rooted g o) (t : X) :
    (∑ w, marks A (g w) t) =
      Fintype.card C * (univ.filter fun z => Failed A (g (t,z)) o).card := by
  have hc (c : C) : (∑ w, if g w c = t ∧ Failed A (g w) c then 1 else 0) =
      (univ.filter fun z => Failed A (g (t,z)) o).card := by
    obtain ⟨e,π,hπ,he⟩ := h.reroot c
    calc
      _ = ∑ w : X × Ω, if w.1 = t ∧ Failed A (g w) o then 1 else 0 := by
        refine Fintype.sum_equiv e _ _ fun w => ?_
        have hr := failed_reindex A π (he w) c
        rw [hπ] at hr
        have hg := he w c
        rw [hπ,h.root] at hg
        simp only [hg,hr]
      _ = _ := by
        rw [Fintype.sum_prod_type,sum_eq_single t]
        · simp
        · intro u _ hu
          simp [hu]
        · simp
  simp only [marks,card_filter]
  rw [sum_comm]
  simpa only [card_filter, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] using
    sum_congr (s₁ := univ) rfl (fun c _ => hc c)

variable [Fintype I] [Nonempty Ω] [Nonempty X]

/-- Delete once on all axes. Bounds are cross-multiplied exact counts. -/
theorem delete_rooted (A : X → Finset G) (g : I → X × Ω → C → X)
    (o : C) (d : ℕ) (hr : ∀ i, Rooted (g i) o)
    (hd : ∀ i w, DimLE (pool A (g i w)) d) :
    ∃ E : Finset X, E.card * Fintype.card C ≤ 2 * Fintype.card I * d * Fintype.card X ∧
      ∀ i t, 2 * (univ.filter fun z => Failed (drop A E) (g i (t,z)) o).card ≤
        Fintype.card Ω := by
  obtain ⟨E,hE,hf⟩ := delete_count A g
  refine ⟨E,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := X × Ω))
    calc
      _ = E.card * (Fintype.card (X × Ω) * Fintype.card C) := by ring
      _ ≤ _ := hE
      _ ≤ _ := Nat.mul_le_mul_left _ (energy_le hd)
      _ = _ := by ring
  · intro i t
    have hi := hf i t
    rw [marks_sum _ (hr i),Fintype.card_prod] at hi
    let : Nonempty C := ⟨o⟩
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Fintype.card_pos (α := X))
      (Fintype.card_pos (α := C)))
    calc
      _ = 2 * Fintype.card X * (Fintype.card C *
          (univ.filter fun z => Failed (drop A E) (g i (t,z)) o).card) := by ring
      _ ≤ _ := hi
      _ = _ := by ring

end Scales.Double.Delete
