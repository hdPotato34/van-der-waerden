import DTransportGrowth

/-!
Common proposals by greedy averaging over all tasks. The chosen proposals
produce actual finite paths. No lower bound on the probability of any
particular path, or conditioning on a later bridge, is involved.
-/

noncomputable section
namespace Scales.Double.Transport.Walk
open Finset
open scoped Classical

variable {X D T : Type} {d : D → Equiv.Perm X} {Y A : Finset X} {J : ℕ}

def reach (d : D → Equiv.Perm X) (Y A : Finset X) (q : ℕ → D) : ℕ → Finset X
  | 0 => A
  | t+1 => advance Y (reach d Y A q t) (d (q t))

theorem reach_sub (h : A ⊆ Y) (q : ℕ → D) (J : ℕ) :
    reach d Y A q J ⊆ Y := by
  induction J with
  | zero => exact h
  | succ j ih => exact advance_sub _ ih

theorem sub_reach (q : ℕ → D) (J : ℕ) :
    A ⊆ reach d Y A q J := by
  induction J with
  | zero => exact Subset.rfl
  | succ j ih => exact ih.trans (sub_advance _)

theorem reach_congr {q q' : ℕ → D} (he : ∀ t < J, q t = q' t) :
    reach d Y A q J = reach d Y A q' J := by
  induction J with
  | zero => rfl
  | succ j ih =>
    rw [reach,reach, he j (Nat.lt_succ_self _), ih (fun t ht => he t (Nat.lt_succ_of_lt ht))]

def Path (d : D → Equiv.Perm X) (Y : Finset X) (q : ℕ → D) (J : ℕ) (x : ℕ → X) : Prop :=
  (∀ t ≤ J, x t ∈ Y) ∧ ∀ t < J, x (t+1) = x t ∨ x (t+1) = d (q t) (x t)

theorem path_of_mem (h : A ⊆ Y) {q : ℕ → D} {y : X} (hy : y ∈ reach d Y A q J) :
    ∃ x, x 0 ∈ A ∧ x J = y ∧ Path d Y q J x := by
  induction J generalizing y with
  | zero =>
    exact ⟨fun _ => y, hy, rfl, fun _ _ => h hy, fun _ ht => by omega⟩
  | succ j ih =>
    have hy' := reach_sub h q _ hy
    have hp : ∃ z ∈ reach d Y A q j, y = z ∨ y = d (q j) z := by
      rcases mem_advance.mp hy with hz | ⟨_,z,hz,rfl⟩
      · exact ⟨y,hz,Or.inl rfl⟩
      · exact ⟨z,hz,Or.inr rfl⟩
    obtain ⟨z,hz,hm⟩ := hp
    obtain ⟨x,hx,hj,hs,hm'⟩ := ih hz
    refine ⟨fun t => if t ≤ j then x t else y,by simpa using hx,by simp,?_,?_⟩
    · intro t _
      dsimp only
      split
      · exact hs _ ‹_›
      · exact hy'
    · intro t ht
      by_cases he : t = j
      · simpa [he,hj] using hm
      · have hle : t+1 ≤ j := by omega
        simpa [hle,show t ≤ j by omega] using hm' t hle

variable [Fintype X] [Fintype D] [Nonempty D] [Fintype T]
variable {φ : ℝ} {S : T → Finset X}

/-- One proposal suffices for all tasks when progress is measured in sum. -/
theorem choose_one (h : Stochastic (kernel d)) (hc : Conducts (kernel d) Y φ)
    (hφ : 0 ≤ φ) (ha : ∀ a, (S a).Nonempty) (hs : ∀ a, S a ⊆ Y) :
    ∃ i, (∑ a, score Y (advance Y (S a) (d i))) ≤ (1-φ/2)*∑ a, score Y (S a) := by
  by_contra! hn
  have ht := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hn i)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at ht
  apply ht.not_ge
  simp only [mul_sum]
  exact sum_le_sum fun a _ => contraction h hc hφ (ha a) (hs a)

/-- Greedy induction. The path choices for different tasks may differ,
but the entire proposal schedule is fixed simultaneously. -/
theorem choose_many (h : Stochastic (kernel d)) (hc : Conducts (kernel d) Y φ)
    (hφ : 0 ≤ φ) (hu : φ ≤ 2) (ha : ∀ a, (S a).Nonempty) (hs : ∀ a, S a ⊆ Y) (J : ℕ) :
    ∃ q : ℕ → D, (∑ a, score Y (reach d Y (S a) q J)) ≤
      (1-φ/2)^J * ∑ a, score Y (S a) := by
  induction J with
  | zero =>
    obtain ⟨i⟩ := ‹Nonempty D›
    exact ⟨fun _ => i,by simp [reach]⟩
  | succ j ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨i,hi⟩ := choose_one (S := fun a => reach d Y (S a) q j)
      h hc hφ (fun a => (ha a).mono (sub_reach _ _)) (fun a => reach_sub (hs a) _ _)
    let q' := fun t => if t = j then i else q t
    have he : ∀ t < j, q' t = q t := fun t ht => by simp [q',ht.ne]
    refine ⟨q',?_⟩
    simp only [reach,reach_congr he,show q' j = i by simp [q'],pow_succ',mul_assoc]
    exact hi.trans (mul_le_mul_of_nonneg_left hq (by linarith))

#print axioms path_of_mem
#print axioms choose_many

end Scales.Double.Transport.Walk
