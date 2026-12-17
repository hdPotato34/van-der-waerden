import DPacketBudget

/-! Failure probabilities under finite uniform sampling. -/
noncomputable section
namespace Scales.Double.Delete
open Finset Function
open scoped Classical BigOperators

def reject (p : Prop) : ℝ := if p then 0 else 1

def miss {X : Type} [Fintype X] (P : X → Prop) := 𝔼 x, reject (P x)

variable {X J : Type} [Fintype X] {P Q : X → Prop} {q : ℝ}

theorem miss_mono (h : ∀ x, P x → Q x) : miss Q ≤ miss P := by
  refine expect_le_expect fun x _ => ?_
  by_cases hx : P x
  · simp [reject,hx,h x hx]
  · simp [reject,hx]
    split <;> norm_num

theorem miss_congr (h : ∀ x, P x ↔ Q x) : miss P = miss Q := by
  rw [show P = Q from funext fun x => propext (h x)]

theorem miss_and (P Q : X → Prop) :
    miss (fun x => P x ∧ Q x) ≤ miss P + miss Q := by
  unfold miss
  rw [← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  by_cases h : P x <;> by_cases g : Q x <;> simp [reject,h,g]

theorem miss_forall (s : Finset J) (T : J → X → Prop) (h : ∀ j ∈ s, miss (T j) ≤ q) :
    miss (fun x => ∀ j ∈ s, T j x) ≤ s.card * q := by
  calc
    _ ≤ 𝔼 x, ∑ j ∈ s, reject (T j x) := by
      refine expect_le_expect fun x _ => ?_
      have hn (j) (_ : j ∈ s) : 0 ≤ reject (T j x) := by unfold reject; split <;> norm_num
      by_cases h' : ∀ j ∈ s, T j x
      · simpa only [reject,ite_eq_left h'] using sum_nonneg hn
      · obtain ⟨j,hj⟩ := not_forall.mp h'
        have hj' := Classical.byContradiction (fun hj' : j ∉ s => hj (fun h => (hj' h).elim))
        have hf : ¬ T j x := fun h => hj (fun _ => h)
        simpa [reject,h',hf] using single_le_sum hn hj'
    _ ≤ ∑ _j ∈ s, q := by rw [expect_sum_comm]; exact sum_le_sum h
    _ = _ := by simp

theorem miss_all [Fintype J] (T : J → X → Prop) (h : ∀ j, miss (T j) ≤ q) :
    miss (fun x => ∀ j, T j x) ≤ Fintype.card J * q := by
  simpa using miss_forall univ T (fun j _ => h j)

theorem miss_perm (e : Equiv.Perm X) (h : ∀ x, P x ↔ Q (e x)) : miss P = miss Q :=
  Fintype.expect_equiv e _ _ fun x => congrArg reject (propext (h x))

theorem miss_le_one [Nonempty X] (P : X → Prop) : miss P ≤ 1 := by
  refine expect_le univ_nonempty fun x _ => ?_
  unfold reject
  split <;> norm_num

theorem miss_card (P : X → Prop) :
    miss P = ((univ.filter fun x => ¬ P x).card : ℝ) / Fintype.card X := by
  unfold miss
  rw [Fintype.expect_eq_sum_div_card,card_filter,Nat.cast_sum]
  congr 1
  exact sum_congr rfl fun x _ => by by_cases h : P x <;> simp [reject,h]

theorem miss_markov [Nonempty X] [Fintype J] [Nonempty J] (T : X → J → Prop)
    {η : ℝ} (hη : 0 < η) (h : ∀ j, miss (fun x => T x j) ≤ q) :
    miss (fun x => miss (T x) ≤ η) ≤ q / η := by
  rw [le_div_iff₀ hη]
  unfold miss
  rw [expect_mul]
  calc
    _ ≤ 𝔼 x, 𝔼 j, reject (T x j) := by
      refine expect_le_expect fun x _ => ?_
      by_cases h' : miss (T x) ≤ η
      · have hn : 0 ≤ miss (T x) := by rw [miss_card]; positivity
        change reject (miss (T x) ≤ η) * η ≤ miss (T x)
        simpa [reject,h'] using hn
      · change reject (miss (T x) ≤ η) * η ≤ miss (T x)
        simpa [reject,h'] using (not_le.mp h').le
    _ ≤ _ := by rw [expect_comm]; exact expect_le univ_nonempty fun j _ => h j

variable [DecidableEq J] [Fintype J] [Nonempty X]

theorem miss_resample (j : J) (T : (J → X) → Prop) :
    miss T = 𝔼 a, miss (fun x => T (update a j x)) := by
  let e : (J → X) × X → (J → X) × X := fun p => (update p.1 j p.2,p.1 j)
  have he : Involutive e := by rintro ⟨a,x⟩; simp [e]
  calc
    _ = 𝔼 a : J → X, 𝔼 _ : X, reject (T a) := by simp only [Fintype.expect_const,miss]
    _ = _ := by
      unfold miss
      rw [← expect_product',← expect_product',univ_product_univ]
      exact Fintype.expect_equiv (⟨e,e,he,he⟩ : Equiv.Perm _) _ _ fun p => by
        change reject (T p.1) = reject (T (e (e p)).1)
        rw [he p]

/-- Local tests at distinct coordinates may share fixed data but each
is insensitive to resampling any of the other tested coordinates. -/
theorem miss_trials (s : Finset J) (T : J → (J → X) → Prop) (hq : 0 ≤ q)
    (h : ∀ i ∈ s, ∀ a, miss (fun x => T i (update a i x)) ≤ q)
    (hi : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a x, T i (update a j x) ↔ T i a) :
    miss (fun a => ∃ i ∈ s, T i a) ≤ q ^ s.card := by
  induction s using Finset.induction_on with
  | empty => rw [card_empty,pow_zero]; exact miss_le_one _
  | @insert j s hj ih =>
    let U := fun a => ∃ i ∈ s, T i a
    have hm : miss U ≤ q ^ s.card := ih (fun i hin => h i (mem_insert_of_mem hin))
      (fun i hin l hln => hi i (mem_insert_of_mem hin) l (mem_insert_of_mem hln))
    rw [card_insert_of_notMem hj,pow_succ,miss_resample j]
    apply le_trans _ (mul_le_mul_of_nonneg_right hm hq)
    unfold miss
    rw [expect_mul]
    refine expect_le_expect fun a _ => ?_
    have hu (x) : (∃ i ∈ insert j s, T i (update a j x)) ↔ T j (update a j x) ∨ U a := by
      simp only [exists_mem_insert]
      apply or_congr_right
      exact exists_congr fun i => and_congr_right fun hin =>
        hi i (mem_insert_of_mem hin) j (mem_insert_self _ _)
          (by rintro rfl; contradiction) a x
    simp only [hu]
    by_cases ha : U a
    · simp [ha,reject]
    · simpa [ha,reject,miss] using h j (mem_insert_self _ _) a

end Scales.Double.Delete
