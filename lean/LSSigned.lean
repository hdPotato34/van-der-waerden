import LSMoment
import Pinning.Arrangement

/-! Signing a coded family with bounded multiplicities. -/
noncomputable section
namespace Scales.Convolution
open scoped Classical
open Finset Real Scales.Balance

variable {α : Type} {ε : ℝ} {D k cost : ℕ}

def Repeats (D : ℕ) (w : Fin k → α) : Prop :=
  ∀ J : Finset (Fin k), (∀ j ∈ J, ∀ l ∈ J, w j = w l) → J.card ≤ D

theorem Repeats.bound {w : Fin k → α} (h : Repeats D w) (x : α) : mult w x ≤ D := by
  unfold mult
  exact_mod_cast h (univ.filter fun j => w j = x) (fun _ hj _ hl => (mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm)

theorem Repeats.squares [Fintype α] {w : Fin k → α} (h : Repeats D w)
    {u : α → ℝ} (hu : ∀ x, |u x| ≤ mult w x) :
    ∑ x, (u x)^2 ≤ (D:ℝ)*k := by
  rw [← total w, mul_sum]
  apply sum_le_sum
  intro x _
  rw [← sq_abs, sq]
  exact mul_le_mul ((hu x).trans (h.bound x)) (hu x) (abs_nonneg _) (by positivity)

theorem signed_count [Fintype α] {w : Fin k → α} (h : Repeats D w)
    (hD : 0 < D) (he : 0 < ε) :
    ((bad w ε).card : ℝ) ≤ signTail ε k D * 2^Fintype.card α := by
  have hsq := h.squares (u := mult w) (fun x => (abs_of_nonneg (by unfold mult; positivity)).le)
  have e (f : α → Bool) : weightedScore (mult w) f = score w f :=
    collect w (fun x => Balance.sign (f x))
  simpa only [bad,e] using weighted_count (mult w) hsq hD he

theorem signed_avoid {ι β : Type} [Fintype ι] [Fintype β] (W : ι → Fin k → β)
    (hw : ∀ i, Repeats D (W i)) (hD : 0 < D) (he : 0 < ε)
    (hh : (Fintype.card ι : ℝ) * signTail ε k D < 1) :
    ∃ f : β → Bool, ∀ i, |score (W i) f| < ε*k := by
  let E := fun i => bad (W i) ε
  have hlt : (univ.biUnion E).card < (univ : Finset (β → Bool)).card := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    calc
      _ ≤ ((∑ i, (E i).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
      _ = ∑ i, ((E i).card : ℝ) := by rw [Nat.cast_sum]
      _ ≤ ∑ _i : ι, signTail ε k D * 2^Fintype.card β :=
        sum_le_sum fun i _ => signed_count (hw i) hD he
      _ = (Fintype.card ι : ℝ) * signTail ε k D * 2^Fintype.card β := by
        simp only [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
      _ < 1 * (2:ℝ)^Fintype.card β := mul_lt_mul_of_pos_right hh (by positivity)
      _ = ((univ : Finset (β → Bool)).card : ℝ) := by simp
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨f,fun i => ?_⟩
  by_contra! h
  exact hf (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

theorem signed_simultaneous (A : Finset (Fin k → α)) (hw : ∀ w ∈ A, Repeats D w)
    (hD : 0 < D) (he : 0 < ε) (hh : (A.card : ℝ) * signTail ε k D < 1) :
    ∃ f : α → Bool, ∀ w ∈ A, |score w f| < ε*k := by
  let L := A.biUnion fun w => univ.image w
  let W := fun w : ↥A => fun i : Fin k => (⟨w.val i,mem_biUnion.mpr
    ⟨w.val,w.property,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩⟩ : ↥L)
  have hw' (w : ↥A) : Repeats D (W w) := by
    intro J h
    exact hw w.val w.property J (fun j hj l hl => congrArg Subtype.val (h j hj l hl))
  obtain ⟨f,hf⟩ := signed_avoid W hw' hD he (by simpa using hh)
  let g : α → Bool := fun x => if h : x ∈ L then f ⟨x,h⟩ else false
  refine ⟨g, fun w h => ?_⟩
  have hg : score w g = score (W ⟨w,h⟩) f := by
    apply sum_congr rfl
    intro i _
    have hmem : w i ∈ L := (W ⟨w,h⟩ i).property
    simp [g,hmem,W]
  rw [hg]
  exact hf _

theorem signed_coded {δ : Type} [Nonempty δ] (W : δ → Fin k → α)
    (h : Pinning.Coded W cost) (D : ℕ) (hD : 0 < D) (he : 0 < ε)
    (hh : (cost:ℝ) * (2*Real.exp (-(ε^2)*(k:ℝ)/(2*D))) < 1) :
    ∃ f : α → Bool, ∀ x,
      (∀ J : Finset (Fin k), (∀ j ∈ J, ∀ l ∈ J, W x j = W x l) → J.card ≤ D) →
      |Scales.Balance.score (W x) f| < ε*k := by
  obtain ⟨c,hc⟩ := h
  let A := (univ.image fun i : Fin cost => W (Function.invFun c i)).filter (Repeats D)
  have hA : A.card ≤ cost := (card_filter_le _ _).trans (card_image_le.trans (by simp))
  have hpos : 0 ≤ signTail ε k D := by unfold signTail; positivity
  obtain ⟨f,hf⟩ := signed_simultaneous A (fun _ hw => (mem_filter.mp hw).2) hD he
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hA : (A.card:ℝ) ≤ cost)
      hpos) hh)
  refine ⟨f, fun t ht => hf _ ?_⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨c t,mem_univ _,hc _ _ (Function.invFun_eq ⟨t,rfl⟩)⟩,ht⟩

end Scales.Convolution
