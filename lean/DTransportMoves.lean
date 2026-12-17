import DTransportReindex
import DPacketBudget

/-! From the local numerical spans of packet-transport to the moves of §3. -/

noncomputable section
namespace Scales.Double.Transport
open Finset Delete
open scoped Classical

variable {I A D G : Type} [Fintype I] [Fintype D] [AddCommGroup G] {B : ℝ}

omit [Fintype I] in
theorem rows_of_budget [Fintype A] {u : I → G} {v : A → G}
    (h : ∀ i, ∃ s, Budget B s (u i) ∧ (∀ x ∈ s, ∃ a, v a = x)) :
    ∃ M : I → A → ℤ, Rows M B ∧ u = mv M v := by
  have hr : ∀ i, ∃ w : A → ℤ, (∑ a, |(w a : ℝ)|) ≤ B ∧ ∑ a, w a • v a = u i := by
    intro i
    obtain ⟨s, ⟨c,hc,he⟩, hs⟩ := h i
    rw [← he]
    exact reindex hs hc
  choose M hm he using hr
  exact ⟨M, hm, (funext he).symm⟩

/-- The supporting set can be chosen independently for every output entry.
In particular, there is no need for a common successful bridge.
The second hypothesis covers old auxiliary lists by the new ones. -/
theorem step_of_budget {k k' : I → G} {u : A → G} {u' : D → G}
    (forward : ∀ i, ∃ s, Budget B s (k' i) ∧
      (∀ x ∈ s, (∃ j, k j = x) ∨ (∃ d, u' d = x)))
    (backward : ∀ a, ∃ s, Budget B s (u a) ∧ (∀ x ∈ s, ∃ d, u' d = x)) :
    Step B k u k' u' := by
  obtain ⟨T,hT,ht⟩ := rows_of_budget backward
  have hf : ∀ i, ∃ s, Budget B s (k' i) ∧ (∀ x ∈ s, ∃ j, Sum.elim k u' j = x) := by
    intro i
    obtain ⟨s,hs,h⟩ := forward i
    refine ⟨s,hs,fun x hx => ?_⟩
    rcases h x hx with ⟨j,hj⟩ | ⟨d,hd⟩
    · exact ⟨.inl j,hj⟩
    · exact ⟨.inr d,hd⟩
  obtain ⟨P,hP,hp⟩ := rows_of_budget hf
  exact ⟨_,_,T,(split_rows hP).1,(split_rows hP).2,hT,hp.trans (split_mv P k u'),ht⟩

theorem hold {k : I → G} {u : A → G} {u' : D → G}
    (hB : 1 ≤ B) (inc : ∀ a, ∃ d, u' d = u a) : Step B k u k u' := by
  apply step_of_budget
  · intro i
    exact ⟨{k i}, Budget.of_mem (mem_singleton_self _) hB,
      fun x hx => Or.inl ⟨i, (mem_singleton.mp hx).symm⟩⟩
  · intro a
    exact ⟨{u a}, Budget.of_mem (mem_singleton_self _) hB, fun x hx => mem_singleton.mp hx ▸ inc a⟩

#print axioms step_of_budget
#print axioms hold

end Scales.Double.Transport
