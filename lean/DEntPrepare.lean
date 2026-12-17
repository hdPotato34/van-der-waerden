import DEntPrepCost
import DEntOne

/-! The preparation lemma for a finite list of admissible families.
The same shelf and exceptional set serve all families and all eligible frequencies. -/

noncomputable section
namespace Scales.Double.Records
open Finset Function Scales.Upper Real
open scoped Classical BigOperators

variable {p n H : ℕ} [Fact p.Prime] {U L δ : ℝ}
local notation "F" => ZMod p
local notation "X" => Fin (n+1) → ZMod p
local notation "Y" => Fin n → ZMod p

open Admissible

theorem prepare {ι : Type} [Fintype ι] {M b α : ℝ}
    (c : ι → (Fin n → F) → F → ℂ)
    (hc : ∀ i, IsAdmissible (c i)) (hcard : (Fintype.card ι:ℝ) ≤ exp M)
    (hm : 1 ≤ M) (hb : 2 ≤ b) (ha : 0 < α) (_ha' : α ≤ 1/4)
    (hp : prepCost n M b α ≤ log p) :
    ∃ E : Finset (Fin n → F), ∃ R : Finset (Record (Fin n) p),
      (E.card:ℝ) ≤ α/8*(p:ℝ)^n ∧ (R.card:ℝ) ≤ exp (prepCost n M b α) ∧
      (∀ r ∈ R, r.Valid 1 (prepCost n M b α)) ∧
      ∀ x ∉ E, ∀ i ξ, exp (-b) ≤ ‖c i x ξ‖ → ∃ r ∈ R, r.Hit x ξ := by
  obtain ⟨B,h8,hn,hB,hM,hα⟩ := Budget.initial n hm hb ha
  have hl : Budget.size n B ≤ prepCost n M b α := by linarith
  have h := fun i => prepare_one B h8 hn (hl.trans hp) (c i) (hc i)
  unfold Prepared at h
  choose E R he hr hv hh using h
  refine ⟨univ.biUnion E,univ.biUnion R,?_,?_,?_,?_⟩
  · apply (union_card univ E (fun i _ => he i)).trans
    rw [card_univ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hcard (exp_pos _).le).trans hα) (by positivity)
  · apply (union_card univ R (fun i _ => hr i)).trans
    rw [card_univ]
    apply (mul_le_mul_of_nonneg_right hcard (exp_pos _).le).trans
    rw [← exp_add]
    exact exp_le_exp.mpr hM
  · intro r hr'
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr'
    exact ⟨(hv i r hi).1.trans hl,(hv i r hi).2.mono hl (fun _ => id)⟩
  · intro x hx i ξ hξ
    have hxi : x ∉ E i := fun h => hx (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
    obtain ⟨r,hr',hit⟩ := hh i x hxi ξ ((exp_le_exp.mpr (neg_le_neg hB)).trans hξ)
    exact ⟨r,mem_biUnion.mpr ⟨i,mem_univ _,hr'⟩,hit⟩

#print axioms prepare

end Scales.Double.Records
