import LSRestrict
import Mathlib.Topology.Compactness.Compact

/-! A sign assignment for an arbitrary family of finite tests. -/
noncomputable section
namespace Scales.Convolution
open scoped Classical
open Finset Scales.Balance

variable {ι α β : Type}

theorem signed_compact (level k D : ι → ℕ) (ε : ι → ℝ)
    (w : ∀ e, Fin (k e) → α) (A : ι → Set α) (c : ι → α → β)
    (hk : ∀ e, 0 < k e) (hD : ∀ e, 0 < D e) (he : ∀ e, 0 < ε e)
    (hw : ∀ e, ∀ j, w e j ∈ A e)
    (hnest : ∀ e d, level d ≤ level e → ¬ Disjoint (A e) (A d) → A d ⊆ A e)
    (hconst : ∀ e d, level d+2 ≤ level e → ¬ Disjoint (A e) (A d) →
      ∀ i j, c e (w d i) = c e (w d j))
    (hrep : ∀ e, Repeats (D e) (fun j => c e (w e j)))
    (hbudget : ∀ E : Finset ι, ∀ e ∈ E, ∑ d ∈ E.filter (nearby level A e),
      2 * signTail (ε d) (k d) (D d) ≤ 1/2) :
    ∃ f : α → Bool, ∀ e, |score (w e) f| < ε e * k e := by
  let C := fun e => {f : α → Bool | |score (w e) f| < ε e * k e}
  have hc (e) : IsClosed (C e) := by
    let S := {v : Fin (k e) → Bool | |∑ i, Balance.sign (v i)| < ε e * k e}
    have h : Continuous (fun f : α → Bool => fun i => f (w e i)) :=
      continuous_pi (fun i => continuous_apply _)
    exact (isClosed_discrete S).preimage h
  have hfin (E : Finset ι) : (Set.univ ∩ ⋂ e ∈ E, C e).Nonempty := by
    obtain ⟨f,hf⟩ := signed_subfamily E level k D ε w A c
      (fun e _ => hk e) (fun e _ => hD e) (fun e _ => he e)
      (fun e _ => hw e) (fun e _ d _ => hnest e d)
      (fun e _ d _ => hconst e d) (fun e _ => hrep e) (hbudget E)
    exact ⟨f,Set.mem_univ _,Set.mem_iInter₂.mpr hf⟩
  obtain ⟨f,_,hf⟩ := isCompact_univ.inter_iInter_nonempty C hc hfin
  exact ⟨f,Set.mem_iInter.mp hf⟩

end Scales.Convolution
