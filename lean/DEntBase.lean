import DEntDeck
import BatchPeel

/-! A singleton record for a constant. -/

noncomputable section
namespace Scales.Double.Records
open Finset Function Scales.Upper Real
open scoped Classical BigOperators

variable {p n H : ℕ} [Fact p.Prime] {U L δ : ℝ}
local notation "F" => ZMod p
local notation "X" => Fin (n+1) → ZMod p
local notation "Y" => Fin n → ZMod p

open Admissible

def trivialNode (n : ℕ) (a : F) : Node (Fin n) p := ⟨∅,fun _ => a⟩

def trivialRecord (n : ℕ) (a : F) : Record (Fin n) p :=
  ⟨fun _ => True,{trivialNode n a},trivialNode n a,mem_singleton_self _⟩

omit [Fact p.Prime] in
theorem trivialRecord_valid (v : F) (h : 1 ≤ L) (n : ℕ) (a : F) :
    (trivialRecord n a).Valid v L := by
  refine ⟨by simpa [trivialRecord],?_,?_,?_⟩
  · simp [trivialRecord,Depends,trivialNode]
  · simp [trivialRecord,Line,trivialNode]
  · simp [trivialRecord,trivialNode]

theorem prepare_zero {B : ℝ} (h : 1 ≤ L) (hB : 2*B ≤ L)
    {f : (Fin 0 → F) → F → ℂ} (hf : IsAdmissible f) : Prepared f B L := by
  let S := Batch.large f (exp B) 0
  refine ⟨∅,S.image (trivialRecord 0),by simp [exp_nonneg],?_,?_,?_⟩
  · apply (Nat.cast_le.mpr card_image_le).trans
    apply (Batch.card_large hf (exp_pos B) 0).trans
    rw [sq,← exp_add]
    rw [two_mul] at hB
    exact exp_le_exp.mpr hB
  · intro A hA
    obtain ⟨a,_,rfl⟩ := mem_image.mp hA
    exact trivialRecord_valid 1 h 0 a
  · intro x _ r hr
    rw [Subsingleton.elim x 0,exp_neg,← one_div] at hr
    have hr' : r ∈ S := mem_filter.mpr ⟨mem_univ _,hr⟩
    exact ⟨trivialRecord 0 r,mem_image_of_mem _ hr',trivial,rfl⟩

end Scales.Double.Records
