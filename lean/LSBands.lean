import LSTrialCount
import LNTest

/-! One signing of the integers on all the active bands, for all finite lengths
in the indicated ranges with constant upper suffix. Compactness is applied
to full infinite tuples of labels through the finite subfamily lemma. -/
noncomputable section
namespace Scales.Convolution
open Num Finset
open scoped Classical

variable {β : ℕ → Type} {W : ∀ j, ℤ → β j} {active : ℕ → ℕ → Prop}

namespace Trial

theorem budget (hc : BandCodes W)
    (hinit : ∀ j, j < 65536 → ∀ x y, W j x = W j y)
    (E : Finset (Trial W active)) (e : Trial W active) :
    ∑ d ∈ E.filter (nearby Trial.u block e), 2 * signTail d.ε d.r d.D ≤ 1/2 := by
  let S := E.filter (nearby Trial.u block e)
  have hs (d) (hd : d ∈ S) : nearby Trial.u block e d := (mem_filter.mp hd).2
  have he (d) (hd : d ∈ S) : 1/(2:ℝ)^e.u ≤ d.ε := by
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (hs d hd).1)
  refine near_budget e.hu S Trial.ε Trial.r Trial.D (count_nearby hc hinit e S hs)
    ?_ (fun d _ => by unfold D; positivity) ?_ he
  · intro d hd
    have hl := (hs d hd).2.1
    have hK : K (e.u+2) ≤ K (d.u+3) := K_mono (by omega)
    have h : 1/(2:ℝ)^e.u * K (e.u+2) ≤ (d.r:ℝ) :=
      (mul_le_mul (he d hd) (by exact_mod_cast hK) (by positivity)
        (by unfold ε; positivity)).trans d.lo
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at h
    exact h
  · intro d hd
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hs d hd).1 _))

end Trial

/-- If each single-level label has a small word count and low multiplicity
on its own active steps, the same signing works at every level. -/
theorem signed_bands (W : ∀ j, ℤ → β j) (active : ℕ → ℕ → Prop)
    (hc : BandCodes W)
    (hinit : ∀ j, j < 65536 → ∀ x y, W j x = W j y)
    (hrep : ∀ u, 65536 ≤ u → ∀ (a : ℤ) (d : ℕ), active u d →
      Repeats (2^(2*u^4)) (fun i : Fin (K (u+3)) => W u (a + (i.val:ℤ)*(d:ℤ)))) :
    ∃ f : ℤ → Bool, BandSigned W active f := by
  obtain ⟨g,hg⟩ := signed_compact (ι := Trial W active) Trial.u Trial.r Trial.D
    Trial.ε Trial.w Trial.block Trial.cls Trial.pos
    (fun _ => by unfold Trial.D; positivity)
    (fun _ => by unfold Trial.ε; positivity)
    Trial.mem_block Trial.nested (fun e d h _ => e.constant d h) (Trial.repeats hrep)
    (fun E e _ => Trial.budget hc hinit E e)
  refine ⟨fun x => g (fun j => W j x), ?_⟩
  intro u hu a d hd r hl hr hs
  let e : Trial W active := ⟨u,r,bandWord W r a d,hu,hl,hr,⟨a,d,hd,rfl⟩,hs⟩
  exact hg e

end Scales.Convolution
