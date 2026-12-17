import DTransferCube
import DTransferState

/-! A sample of K independent anchors misses an extra independent
point in a prescribed set with probability at most 1/(K+1). -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Function Transport Transport.Walk
open scoped Classical BigOperators

namespace Anchor

variable {I G : Type} [DecidableEq I] [Fintype I] [Fintype G] [Nonempty G]

def sole (P : G → Prop) (i : I) (x : I → G) :=
  P (x i) ∧ ∀ j, P (x j) → j = i

omit [DecidableEq I] [Fintype G] [Nonempty G] in
theorem single (P : G → Prop) (x : I → G) : (∑ i, bit (sole P i x)) ≤ 1 := by
  by_cases h : ∃ i, sole P i x
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact bit_le _
    intro j _ hne
    have hj : ¬ sole P j x := fun hj => hne (hi.2 _ hj.1)
    simp [bit,hj]
  push Not at h
  simp [bit,h]

omit [Nonempty G] in
theorem symmetric (P : G → Prop) (i j : I) :
    (𝔼 x, bit (sole P i x)) = 𝔼 x, bit (sole P j x) := by
  let e := Equiv.swap i j
  have he : e.symm j = i := by simp [e]
  apply Fintype.expect_equiv (e.arrowCongr (Equiv.refl G))
  intro x
  apply congrArg bit
  apply propext
  change sole P i x ↔ sole P j (fun t => x (e.symm t))
  unfold sole
  simp only [he]
  refine and_congr_right fun _ => ⟨fun h t ht => e.symm.injective ((h _ ht).trans he.symm),?_⟩
  intro h t ht
  have h' := h (e t) (by simpa using ht)
  exact e.injective (h'.trans (by simp [e]))

theorem solo (P : G → Prop) (i : I) :
    (𝔼 x, bit (sole P i x)) ≤ 1/(Fintype.card I : ℝ) := by
  let : Nonempty I := ⟨i⟩
  rw [le_div_iff₀ (by positivity),mul_comm]
  calc
    _ = ∑ _j : I, 𝔼 x, bit (sole P i x) := by simp
    _ = ∑ j : I, 𝔼 x, bit (sole P j x) := sum_congr rfl (fun j _ => symmetric P i j)
    _ ≤ _ := by rw [← expect_sum_comm]; exact expect_le univ_nonempty (fun x _ => single P x)

theorem sample (P : G → Prop) (K : ℕ) :
    (𝔼 a, 𝔼 b : Fin K → G, Delete.reject (P a → ∃ j, P (b j))) ≤ 1/((K:ℝ)+1) := by
  have h := solo P (0 : Fin (K+1))
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at h
  apply le_trans _ h
  apply le_of_eq
  rw [← expect_product',univ_product_univ]
  apply Fintype.expect_equiv (Fin.consEquiv (n:=K) (fun _ => G))
  rintro ⟨a,b⟩
  change Delete.reject (P a → ∃ j, P (b j)) = bit (sole P 0 (Fin.cons a b))
  have hs : sole P 0 (Fin.cons a b) ↔ ¬ (P a → ∃ j, P (b j)) := by
    simp only [sole,Fin.cons_zero,not_imp]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro h ⟨j,hj⟩
      exact j.succ_ne_zero (h j.succ (by simpa using hj))
    · intro h j hj
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact (h ⟨j,by simpa using hj⟩).elim
  unfold bit Delete.reject
  split <;> split <;> tauto

end Anchor

variable {n U : ℕ} [NeZero U]

theorem choose_anchor (i : Fin n) (P : Index U n → Prop) (K : ℕ) :
    ∃ A : Fin K → ZMod U, Delete.miss (fun z => P z → ∃ j, P (update z i (A j))) ≤
      1/((K:ℝ)+1) := by
  suffices h : (𝔼 A : Fin K → ZMod U, Delete.miss (fun z => P z →
      ∃ j, P (update z i (A j)))) ≤ 1/((K:ℝ)+1) by
    obtain ⟨A,_,ha⟩ := exists_le_of_expect_le univ_nonempty h
    exact ⟨A,ha⟩
  unfold Delete.miss
  rw [expect_comm,resample i]
  apply expect_le univ_nonempty
  intro z _
  simp only [update_idem]
  exact Anchor.sample (fun a => P (update z i a)) K

theorem anchors {X : Type} [Fintype X] (axis : X → Fin n)
    (T : X → Index U n → Prop) (K : ℕ) :
    ∃ A : X → Fin K → ZMod U, (𝔼 z, bit (¬∀ x, T x z →
      ∃ j, T x (update z (axis x) (A x j)))) ≤ Fintype.card X / ((K:ℝ)+1) := by
  choose A ha using fun x => choose_anchor (axis x) (T x) K
  refine ⟨A,?_⟩
  have h := Delete.miss_all (fun x z => T x z → ∃ j, T x (update z (axis x) (A x j))) ha
  rw [← mul_div_assoc,mul_one] at h
  apply le_trans _ h
  apply le_of_eq
  apply expect_congr rfl
  intro z _
  unfold bit Delete.reject
  split <;> first | rfl | (split <;> first | rfl | contradiction)

#print axioms anchors

end Scales.Double.Transfer
