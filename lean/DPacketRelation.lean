import DPacketBlock

/-! Independent blocks for each target offset and the union bound in Lemma 1. -/
noncomputable section
namespace Scales.Double.Delete
open Finset Function
open scoped Classical BigOperators

variable {I G : Type} [DecidableEq I] [AddCommGroup G] [DecidableEq G] [Fintype G]
  {k H R : ℕ} {S : Finset I} {i : I} {D : (I → G) → Finset G}

/-- Even a nonzero target offset consumes at most one of the H+1 blocks. -/
theorem block_bound (h : Stable D k) (i : I) (t : I → G) (x y : G) (d : Slot k H) :
    miss (fun a : Axis G k H => ∃ j, Pass D i (update t i (x+y+entry a d))
      x y (entry a d) (a j)) ≤ (1/2)^H := by
  let s := univ.erase (block d)
  let T := fun j (a : Axis G k H) =>
    Pass D i (update t i (x+y+entry a d)) x y (entry a d) (a j)
  have hs : s.card = H := by simp [s]
  have ht : miss (fun a => ∃ j ∈ s, T j a) ≤ (1/2)^s.card := by
    refine miss_trials s T (by norm_num) ?_ ?_
    · intro j hj a
      simp only [T,entry_update a d (mem_erase.mp hj).1,update_self]
      exact miss_pass h _ _ _ _ _ (update_self _ _ _)
    · intro j _ l hl hne a z
      simp only [T,entry_update a d (mem_erase.mp hl).1,update_of_ne hne]
  rw [hs] at ht
  exact le_trans (miss_mono fun a ⟨j,_,hj⟩ => ⟨j,hj⟩) ht

variable [Fintype I]

theorem offset_bound (h : Stable D k) (hr : ∀ t, (D t).card ≤ R)
    (hi : i ∈ S) (t : I → G) (x y : G) {f : I → Slot k H} (hf : f ∈ choices S k H) :
    miss (fun A : Offsets I G k H => ∀ z ∈ D (shifted A f (update t i (x+y))),
      Budget (cost R k) (support D A S i t x y) z) ≤ (1/2)^H := by
  rw [miss_resample i]
  refine expect_le univ_nonempty fun A _ => ?_
  apply le_trans _ (block_bound h i (shifted A f t) x y (f i))
  refine miss_mono fun a hp => ?_
  obtain ⟨j,hj⟩ := hp
  have he : shifted (update A i a) f (update t i (x+y)) =
      update (shifted A f t) i (x+y+entry a (f i)) := by
    funext l
    by_cases hl : l = i <;> simp [shifted,hl]
  apply pass_budget (update A i a) t x y hr hf hi (j := j)
  rwa [he,update_self]

/-- Equation (6) for the original numerical frequencies. -/
theorem relation_bound (h : Stable D k) (hr : ∀ t, (D t).card ≤ R)
    (hi : i ∈ S) (t : I → G) (x y : G) (H : ℕ) :
    miss (fun A : Offsets I G k H => Relation D A (cost R k) S i t x y) ≤
      (ell k H : ℝ) ^ S.card * (1/2)^H := by
  have hb := miss_forall (choices S k H)
    (fun f (A : Offsets I G k H) => ∀ z ∈ D (shifted A f (update t i (x+y))),
      Budget (cost R k) (support D A S i t x y) z)
    (fun _ hf => offset_bound h hr hi t x y hf)
  rw [card_choices,Nat.cast_pow] at hb
  apply le_trans _ hb
  exact miss_mono fun A ha z hz => by
    obtain ⟨f,hf,hz⟩ := mem_biUnion.mp hz
    exact ha f hf z hz

#print axioms relation_bound

end Scales.Double.Delete
