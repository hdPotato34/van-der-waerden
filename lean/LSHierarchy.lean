import LSFlip

/-!
# Signing words with nested blocks

A test is a word of labels, a tolerance and a level. Its block is a set of
labels containing the word. Intersecting blocks are nested in level order.
Each test has a partition into classes on which signs can be flipped together.
The test only pays for tests in its own block at its level or one level below.
For earlier levels the partition is constant along each relevant word.
-/
noncomputable section
namespace Scales.Convolution
open scoped Classical
open Finset Scales.Balance

variable {ι α β : Type}

def nearby (level : ι → ℕ) (A : ι → Set α) (e d : ι) : Prop :=
  level d ≤ level e ∧ level e ≤ level d + 1 ∧ ¬ Disjoint (A e) (A d)

private def admissible (level : ι → ℕ) (A : ι → Set α) (e d : ι) : Prop :=
  level d ≤ level e ∨ Disjoint (A e) (A d)

private theorem far_cases {level : ι → ℕ} {A : ι → Set α} {e d : ι}
    (had : admissible level A e d) (hn : ¬ nearby level A e d) :
    Disjoint (A e) (A d) ∨ (level d + 2 ≤ level e ∧ ¬ Disjoint (A e) (A d)) := by
  by_cases h : Disjoint (A e) (A d)
  · exact Or.inl h
  have h1 := had.resolve_right h
  have h2 : ¬ level e ≤ level d + 1 := fun h2 => hn ⟨h1,h2,h⟩
  exact Or.inr ⟨by omega,h⟩

theorem signed_hierarchy [Fintype α] [Fintype β]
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
  let q := fun e => signTail (ε e) (k e) (D e)
  let F := fun e => bad (w e) (ε e)
  have hp (d) : 0 ≤ q d := by unfold q signTail; positivity
  have hn (e) (h : e ∈ E) : 0 ≤ q e ∧ 2*q e < 1 := by
    have hm : e ∈ E.filter (nearby level A e) := by
      have hw' := hw e h ⟨0,hk e h⟩
      exact mem_filter.mpr ⟨h,le_rfl,by omega, fun hd => Set.disjoint_left.mp hd hw' hw'⟩
    have hu : 2*q e ≤ 1/2 :=
      (single_le_sum (f := fun d => 2*q d) (fun d _ => mul_nonneg (by norm_num) (hp d))
        hm).trans (hbudget e h)
    exact ⟨hp e,hu.trans_lt (by norm_num)⟩
  have hc (e) (h : e ∈ E) (d) (hd : d ∈ E) (v) (_ : v ∈ E)
      (hnear : nearby level A e d) (had : admissible level A e v)
      (hfar : ¬ nearby level A e v) : admissible level A d v := by
    rcases far_cases had hfar with hv | ⟨hv,_⟩
    · exact Or.inr (Disjoint.mono_left (hnest e h d hd hnear.1 hnear.2.2) hv)
    · have h1 := hnear.2.1
      exact Or.inl (by omega)
  have hf (e) (h : e ∈ E) (S : Finset ι) (hS : S ⊆ E)
      (hfar : ∀ d ∈ S, admissible level A e d ∧ ¬ nearby level A e d) :
      ((Condition.hit F e S).card : ℝ) ≤ q e * (Condition.good F S).card := by
    have hh : Condition.hit F e S = Condition.good F S ∩ bad (w e) (ε e) := by
      ext z
      simp only [Condition.hit, F, mem_inter]
    rw [hh]
    refine blockFlip_count (A e) (c e) (w e) (hw e h) (hrep e h) (hD e h) (he e h)
      (Condition.good F S) ?_
    intro f z hz
    apply Condition.mem_good.mpr
    intro d hd
    have hv : |score (w d) (blockFlip (A e) (c e) f z)| = |score (w d) z| := by
      rcases far_cases (hfar d hd).1 (hfar d hd).2 with hdis | ⟨hl,hdis⟩
      · congr 1
        apply sum_congr rfl
        intro i _
        have hi : w d i ∉ A e :=
          fun hi => Set.disjoint_left.mp hdis hi (hw d (hS hd) i)
        simp [blockFlip, hi]
      · exact blockFlip_constant (A e) (c e) (w d)
          (fun i => hnest e h d (hS hd) (by omega) hdis (hw d (hS hd) i))
          (hconst e h d (hS hd) hl hdis) f z
    have hz' := Condition.mem_good.mp hz d hd
    simpa only [F,bad,mem_filter,mem_univ,true_and,hv] using hz'
  obtain ⟨f,hf⟩ := Condition.avoid E F level (admissible level A) (nearby level A) q hn
    hbudget hc (fun _ _ _ _ hd => Or.inl hd) hf
  refine ⟨f,fun e h => ?_⟩
  exact lt_of_not_ge fun ht => hf e h (mem_filter.mpr ⟨mem_univ _,ht⟩)

end Scales.Convolution
