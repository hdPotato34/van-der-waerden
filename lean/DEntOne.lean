import DEntPrepCount
import DEntPrepRadius
import DEntBase

/-! Preparing one admissible family at a single threshold. -/

noncomputable section
namespace Scales.Double.Records
open Finset Function Scales.Upper Real
open scoped Classical BigOperators

variable {p n H : ℕ} [Fact p.Prime] {U L δ : ℝ}
local notation "F" => ZMod p
local notation "X" => Fin (n+1) → ZMod p
local notation "Y" => Fin n → ZMod p

open Admissible Budget

theorem prepare_one (B : ℝ) (hB : 8 ≤ B) (hn : (n:ℝ) ≤ B)
    (hp : size n B ≤ log p) (f : (Fin n → F) → F → ℂ) (hf : IsAdmissible f) :
    Prepared f B (size n B) := by
  induction n generalizing B with
  | zero =>
    have hb := size_zero hB
    exact prepare_zero (by linarith) hb hf
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    let D := boost*B
    let L := size n D
    let A := size (n+1) B
    have h₀ : 0 ≤ B := by linarith
    have hd : B ≤ D := le_mul_of_one_le_left h₀ boost_one
    have hd' : 8 ≤ D := hB.trans hd
    have hl : D ≤ L := size_ge n (by linarith)
    have hl₁ : 1 ≤ L := by linarith
    have ha : 8*B*(slots B:ℝ)*L ≤ A := size_step n hB
    have hla : L ≤ A := by
      apply le_trans _ ha
      exact le_mul_of_one_le_left (by linarith)
        (one_le_mul_of_one_le_of_one_le (by linarith) (slot_one hB))
    have he : exp (2*B)^Guard.A0 ≤ (p:ℝ) := by
      apply (pow_le_boost h₀).trans
      apply (exp_le_exp.mpr (hl.trans (hla.trans hp))).trans_eq
      exact exp_log (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
    have hu : 8 ≤ exp (2*B) := by linarith [add_one_le_exp (2*B)]
    have ht : 1 / exp (2*B) ≤ exp (-B) := by
      rw [one_div,← exp_neg,exp_le_exp]
      linarith
    have hs := prepare_deck hu he ht (eligible h₀) (slot_need hB)
      (ih D hd' (by linarith) (hla.trans hp)) hf
    choose T ht' using hs
    exact deck_prepare (exp_pos _) hla (by linarith)
      ((exp_le_exp.mpr (neg_le_neg (hl.trans hla))).trans (eligible h₀))
      ((tree_cost hB hn hl).trans ha) ((plans_cost hB hn hl).trans (exp_le_exp.mpr ha))
      (total hB hn) T ht'

#print axioms prepare_one

end Scales.Double.Records
