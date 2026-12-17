import LSMoment

/-! A finite conditioning argument for a family of events. A test may be
conditioned on any admissible family of other tests. Removing its nearby
tests leaves a family admissible for each of the removed tests. -/
noncomputable section
namespace Scales.Convolution.Condition
open Finset
open scoped Classical

variable {ι Ω : Type} [Fintype Ω]

def good (F : ι → Finset Ω) (A : Finset ι) : Finset Ω :=
  univ.filter fun x => ∀ d ∈ A, x ∉ F d

def hit (F : ι → Finset Ω) (e : ι) (A : Finset ι) : Finset Ω :=
  (good F A) ∩ F e

theorem mem_good {F : ι → Finset Ω} {A : Finset ι} {x : Ω} :
    x ∈ good F A ↔ ∀ d ∈ A, x ∉ F d := by simp [good]

theorem hit_mono (F : ι → Finset Ω) (e : ι) {A S : Finset ι} (h : S ⊆ A) :
    hit F e A ⊆ hit F e S := by
  intro x hx
  obtain ⟨hx,he⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨mem_good.mpr (fun d hd => mem_good.mp hx d (h hd)),he⟩

theorem half (F : ι → Finset Ω) (A : Finset ι) (C : ι → Prop) (q : ι → ℝ)
    (hq : ∑ d ∈ A.filter C, 2*q d ≤ 1/2)
    (h : ∀ d ∈ A.filter C,
      ((hit F d (A.filter (fun w => ¬ C w))).card : ℝ) ≤
      2*q d * (good F (A.filter (fun w => ¬ C w))).card) :
    ((good F (A.filter (fun w => ¬ C w))).card : ℝ) ≤ 2 * (good F A).card := by
  let S := A.filter (fun w => ¬ C w)
  let M := A.filter C
  have hs : good F S ⊆ good F A ∪ M.biUnion (fun d => hit F d S) := by
    intro x hx
    by_cases hxa : x ∈ good F A
    · exact mem_union_left _ hxa
    refine mem_union_right _ ?_
    rw [mem_good] at hxa
    push Not at hxa
    obtain ⟨d,hd,hxd⟩ := hxa
    have hc : C d := by
      by_contra hn
      exact mem_good.mp hx d (mem_filter.mpr ⟨hd,hn⟩) hxd
    exact mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hd,hc⟩,mem_inter.mpr ⟨hx,hxd⟩⟩
  have hu : (good F S).card ≤ (good F A).card + ∑ d ∈ M, (hit F d S).card :=
    (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have hu' : ((good F S).card : ℝ) ≤ (good F A).card + ∑ d ∈ M, ((hit F d S).card:ℝ) := by
    exact_mod_cast hu
  have hm : ∑ d ∈ M, ((hit F d S).card:ℝ) ≤ 1/2 * ((good F S).card:ℝ) := by
    refine (sum_le_sum h).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hq (by positivity)
  change ((good F S).card : ℝ) ≤ _
  linarith

theorem conditional (E : Finset ι) (F : ι → Finset Ω)
    (admitTest near : ι → ι → Prop) (q : ι → ℝ)
    (hn : ∀ d ∈ E, 0 ≤ q d)
    (hb : ∀ e ∈ E, ∑ d ∈ E.filter (near e), 2*q d ≤ 1/2)
    (hc : ∀ e ∈ E, ∀ d ∈ E, ∀ w ∈ E,
      near e d → admitTest e w → ¬ near e w → admitTest d w)
    (hfar : ∀ e ∈ E, ∀ A ⊆ E, (∀ d ∈ A, admitTest e d ∧ ¬ near e d) →
      ((hit F e A).card : ℝ) ≤ q e * (good F A).card)
    (A : Finset ι) (hA : A ⊆ E) (e : ι) (he : e ∈ E) (ha : ∀ d ∈ A, admitTest e d) :
    ((hit F e A).card : ℝ) ≤ 2*q e * (good F A).card := by
  induction A using Finset.strongInductionOn generalizing e with
  | _ A ih =>
    let S := A.filter fun w => ¬ near e w
    have hs : S ⊆ A := filter_subset _ _
    have hse := Finset.Subset.trans hs hA
    have hf := hfar e he S hse fun d hd =>
      ⟨ha d (hs hd), (mem_filter.mp hd).2⟩
    have hu : ∑ d ∈ A.filter (near e), 2*q d ≤ 1/2 := by
      refine le_trans ?_ (hb e he)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hA)
        (fun d hd _ => mul_nonneg (by norm_num) (hn d (mem_filter.mp hd).1))
    have hlo : ((good F S).card : ℝ) ≤ 2 * (good F A).card := by
      apply half F A (near e) q hu
      intro d hd
      obtain ⟨hdA,hed⟩ := mem_filter.mp hd
      have hlt : S ⊂ A := ⟨hs,fun h => (mem_filter.mp (h hdA)).2 hed⟩
      refine ih S hlt hse d (hA hdA) ?_
      exact fun w hw => hc e he d (hA hdA) w (hse hw) hed (ha w (hs hw)) (mem_filter.mp hw).2
    calc
      _ ≤ ((hit F e S).card : ℝ) := by exact_mod_cast card_le_card (hit_mono F e hs)
      _ ≤ _ := hf.trans ((mul_le_mul_of_nonneg_left hlo (hn e he)).trans_eq (by ring))

theorem avoid [Nonempty Ω] (E : Finset ι) (F : ι → Finset Ω)
    (level : ι → ℕ) (admitTest near : ι → ι → Prop) (q : ι → ℝ)
    (hn : ∀ d ∈ E, 0 ≤ q d ∧ 2*q d < 1)
    (hb : ∀ e ∈ E, ∑ d ∈ E.filter (near e), 2*q d ≤ 1/2)
    (hc : ∀ e ∈ E, ∀ d ∈ E, ∀ w ∈ E,
      near e d → admitTest e w → ¬ near e w → admitTest d w)
    (ho : ∀ e ∈ E, ∀ d ∈ E, level d ≤ level e → admitTest e d)
    (hfar : ∀ e ∈ E, ∀ A ⊆ E, (∀ d ∈ A, admitTest e d ∧ ¬ near e d) →
      ((hit F e A).card : ℝ) ≤ q e * (good F A).card) :
    ∃ x : Ω, ∀ e ∈ E, x ∉ F e := by
  have aux (A : Finset ι) (hA : A ⊆ E) : (good F A).Nonempty := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      rcases eq_empty_or_nonempty A with rfl | h
      · exact ⟨Classical.arbitrary Ω,mem_good.mpr (by simp)⟩
      obtain ⟨e,he,hmax⟩ := exists_max_image A level h
      let S := A.erase e
      have hs : S ⊆ A := erase_subset _ _
      have hse := Finset.Subset.trans hs hA
      have hp : (0:ℝ) < (good F S).card := by
        exact_mod_cast card_pos.mpr (ih S (erase_ssubset he) hse)
      have hlt := conditional E F admitTest near q (fun d hd => (hn d hd).1)
        hb hc hfar S hse e (hA he)
        (fun d hd => ho e (hA he) d (hse hd) (hmax d (hs hd)))
      have hlt' : ((hit F e S).card : ℝ) < (good F S).card :=
        hlt.trans_lt (mul_lt_of_lt_one_left hp (hn e (hA he)).2)
      obtain ⟨x,hx,hxo⟩ := exists_mem_notMem_of_card_lt_card
        (show (hit F e S).card < (good F S).card by exact_mod_cast hlt')
      refine ⟨x,mem_good.mpr ?_⟩
      intro d hd
      by_cases hed : d = e
      · subst d
        exact fun hxe => hxo (mem_inter.mpr ⟨hx,hxe⟩)
      exact mem_good.mp hx d (mem_erase.mpr ⟨hed,hd⟩)
  obtain ⟨x,hx⟩ := aux E (Subset.refl _)
  exact ⟨x,mem_good.mp hx⟩

end Scales.Convolution.Condition
