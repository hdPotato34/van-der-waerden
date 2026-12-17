import DTransportReach

/-!
Fix one record class per task and one sequence of proposals working for
all tasks. Remove the union of their unreached sets only once.
-/

noncomputable section
namespace Scales.Double.Transport.Walk
open Finset
open scoped Classical

variable {X D T : Type} {Y E : Finset X} {B : ℝ}

theorem seed {R : Type} (r : X → R) (hy : Y.Nonempty) (he : Y ⊆ E)
    (hb : ((E.image r).card:ℝ) ≤ B) :
    ∃ b, ∃ A ⊆ Y, A.Nonempty ∧ score Y A ≤ B ∧ ∀ x ∈ A, r x = b := by
  let F := fun b => Y.filter (fun x => r x = b)
  obtain ⟨b,hb',hm⟩ := exists_max_image (Y.image r) (fun b => (F b).card) (hy.image r)
  have hn : (F b).Nonempty := by
    obtain ⟨x,hx,hr⟩ := mem_image.mp hb'
    exact ⟨x,mem_filter.mpr ⟨hx,hr⟩⟩
  refine ⟨b, F b, filter_subset _ _, hn, ?_, fun _ hx => (mem_filter.mp hx).2⟩
  have hcnt : Y.card ≤ (Y.image r).card * (F b).card := by
    calc
      _ = ∑ c ∈ Y.image r, (F c).card :=
        card_eq_sum_card_fiberwise (f := r) (fun _ hx => mem_image_of_mem r hx)
      _ ≤ ∑ _ ∈ Y.image r, (F b).card := sum_le_sum hm
      _ = _ := by simp
  have h' : (Y.card:ℝ) ≤ (Y.image r).card * ((F b).card:ℝ) := by exact_mod_cast hcnt
  have hp : 0 < ((F b).card:ℝ) := by exact_mod_cast card_pos.mpr hn
  unfold score
  apply (sub_le_self _ zero_le_one).trans
  exact ((div_le_iff₀ hp).mpr h').trans ((Nat.cast_le.mpr
    (card_le_card (image_mono r he))).trans hb)

variable [Fintype T] [Fintype X] [Fintype D] [Nonempty D] {d : D → Equiv.Perm X} {φ : ℝ}

theorem shared_sets (S : T → Finset X) (J : ℕ)
    (h : Stochastic (kernel d)) (hc : Conducts (kernel d) Y φ)
    (hφ : 0 ≤ φ) (hu : φ ≤ 2) (hs : ∀ a, S a ⊆ Y)
    (ha : ∀ a, (S a).Nonempty) (hw : ∀ a, score Y (S a) ≤ B) :
    ∃ (q : ℕ → D) (Z : Finset X), Z ⊆ Y ∧
      ((Y \ Z).card:ℝ) ≤ Y.card * ((1-φ/2)^J * (Fintype.card T * B)) ∧
      ∀ a, ∀ y ∈ Z, ∃ x, x 0 ∈ S a ∧ x J = y ∧ Path d Y q J x := by
  obtain ⟨q,hq⟩ := choose_many h hc hφ hu ha hs J
  let F := fun a => reach d Y (S a) q J
  let bad := univ.biUnion (fun a => Y \ F a)
  refine ⟨q,Y \ bad,sdiff_subset,?_,?_⟩
  · rw [sdiff_sdiff_self_left]
    calc
      _ ≤ (bad.card:ℝ) := by exact_mod_cast card_le_card inter_subset_right
      _ ≤ ∑ a, ((Y \ F a).card:ℝ) := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ a, Y.card * score Y (F a) := sum_le_sum fun a _ =>
        misses ((ha a).mono (sub_reach _ _)) (reach_sub (hs a) _ _)
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply hq.trans
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
        simpa using sum_le_sum (s := univ) (fun a _ => hw a)
  · intro a y hz
    obtain ⟨hy,hb⟩ := mem_sdiff.mp hz
    have hmem : y ∈ F a := by
      by_contra hn
      exact hb (mem_biUnion.mpr ⟨a,mem_univ _,mem_sdiff.mpr ⟨hy,hn⟩⟩)
    exact path_of_mem (hs a) hmem

theorem shared {R : T → Type} (r : ∀ a, X → R a) (J : ℕ)
    (h : Stochastic (kernel d)) (hc : Conducts (kernel d) Y φ)
    (hφ : 0 ≤ φ) (hu : φ ≤ 2) (hy : Y.Nonempty) (he : Y ⊆ E)
    (hb : ∀ a, ((E.image (r a)).card:ℝ) ≤ B) :
    ∃ (b : ∀ a, R a) (q : ℕ → D) (Z : Finset X), Z ⊆ Y ∧
      ((Y \ Z).card:ℝ) ≤ Y.card * ((1-φ/2)^J * (Fintype.card T * B)) ∧
      ∀ a, ∀ y ∈ Z, ∃ x, r a (x 0) = b a ∧ x J = y ∧ Path d Y q J x := by
  choose b S hs ha hw hr using fun a => seed (r a) hy he (hb a)
  obtain ⟨q,Z,hz,hl,hpath⟩ := shared_sets S J h hc hφ hu hs ha hw
  refine ⟨b,q,Z,hz,hl,?_⟩
  intro a y hy
  obtain ⟨x,hx,hj,hp⟩ := hpath a y hy
  exact ⟨x,hr a _ hx,hj,hp⟩

#print axioms shared

end Scales.Double.Transport.Walk
