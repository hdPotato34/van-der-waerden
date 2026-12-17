import LSHierarchy

/-! Only labels that occur in the finite list of tests need signs.
The class labels may also range over arbitrary sets. -/
noncomputable section
namespace Scales.Convolution
open scoped Classical
open Finset Scales.Balance

variable {ι α β : Type}

theorem signed_subfamily
    (E : Finset ι) (level k D : ι → ℕ) (ε : ι → ℝ)
    (w : ∀ e, Fin (k e) → α) (A : ι → Set α) (c : ι → α → β)
    (hk : ∀ e ∈ E, 0 < k e) (hD : ∀ e ∈ E, 0 < D e) (he : ∀ e ∈ E, 0 < ε e)
    (hw : ∀ e ∈ E, ∀ j, w e j ∈ A e)
    (hnest : ∀ e ∈ E, ∀ d ∈ E, level d ≤ level e → ¬ Disjoint (A e) (A d) → A d ⊆ A e)
    (hconst : ∀ e ∈ E, ∀ d ∈ E, level d+2 ≤ level e → ¬ Disjoint (A e) (A d) →
      ∀ i j, c e (w d i) = c e (w d j))
    (hrep : ∀ e ∈ E, Repeats (D e) (fun j => c e (w e j)))
    (hbudget : ∀ e ∈ E, ∑ d ∈ E.filter (nearby level A e),
      2 * signTail (ε d) (k d) (D d) ≤ 1/2) :
    ∃ f : α → Bool, ∀ e ∈ E, |score (w e) f| < ε e * k e := by
  rcases eq_empty_or_nonempty E with rfl | h
  · exact ⟨fun _ => false, by simp⟩
  let L := E.biUnion (fun e => univ.image (w e))
  have hm (e) (h : e ∈ E) (j) : w e j ∈ L :=
    mem_biUnion.mpr ⟨e,h,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
  obtain ⟨e₀,h₀⟩ := h
  let j₀ : Fin (k e₀) := ⟨0,hk e₀ h₀⟩
  let r : α → ↥L := fun x => if h : x ∈ L then ⟨x,h⟩ else ⟨_,hm e₀ h₀ j₀⟩
  let v := fun e j => r (w e j)
  have hv (e) (h : e ∈ E) (i) : (v e i).val = w e i := by simp [v,r,hm e h i]
  let B := fun e => {x : ↥L | x.val ∈ A e}
  let C := fun e (x : ↥L) => univ.filter (fun y : ↥L => c e y.val = c e x.val)
  have hdis (e d) (hd : ¬ Disjoint (B e) (B d)) : ¬ Disjoint (A e) (A d) := by
    intro h
    exact hd (Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp h hx hy))
  have hW (e) (h : e ∈ E) (i) : v e i ∈ B e := by
    change (v e i).val ∈ A e
    rw [hv e h]
    exact hw e h i
  have hN (e) (h : e ∈ E) (d) (hd : d ∈ E) (hl : level d ≤ level e)
      (ho : ¬ Disjoint (B e) (B d)) : B d ⊆ B e :=
    fun _ hx => hnest e h d hd hl (hdis e d ho) hx
  have hC (e) (h : e ∈ E) (d) (hd : d ∈ E) (hl : level d + 2 ≤ level e)
      (ho : ¬ Disjoint (B e) (B d)) (i j) : C e (v d i) = C e (v d j) := by
    simp only [C, hv d hd, hconst e h d hd hl (hdis e d ho) i j]
  have hR (e) (h : e ∈ E) : Repeats (D e) (fun j => C e (v e j)) := by
    intro J hJ
    apply hrep e h J
    intro i hi j hj
    have hm : v e i ∈ C e (v e i) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    rw [show C e (v e i) = C e (v e j) from hJ i hi j hj] at hm
    have he : c e (v e i).val = c e (v e j).val := (mem_filter.mp hm).2
    simpa only [hv e h] using he
  have hB (e) (h : e ∈ E) : ∑ d ∈ E.filter (nearby level B e),
      2 * signTail (ε d) (k d) (D d) ≤ 1/2 := by
    refine le_trans ?_ (hbudget e h)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by unfold signTail; positivity)
    intro d hd
    obtain ⟨hd,h1,h2,h3⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hd,h1,h2,hdis e d h3⟩
  obtain ⟨f,hf⟩ := signed_hierarchy E level k D ε v B C hk hD he hW hN hC hR hB
  exact ⟨fun x => f (r x),hf⟩

end Scales.Convolution
