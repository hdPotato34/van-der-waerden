import DTransferCube
import Mathlib.Tactic.FieldSimp

/-! Dependent random choice in a finite relation. A selected neighbourhood
has few bad pairs. Its high-degree part provides a uniform core. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset
open scoped Classical BigOperators

variable {X : Type} [Fintype X]

theorem mean_filter (s : Finset X) (P : X → Prop) [DecidablePred P] :
    (𝔼 x, bit (x ∈ s) * bit (P x)) = density (s.filter P) := by
  rw [← mean_mem]
  exact expect_congr rfl fun x _ => by rw [mem_filter,bit_and]

theorem mean_test (P : X → Prop) [DecidablePred P] :
    (𝔼 x, bit (P x)) = density (univ.filter P) := by
  rw [← mean_mem]
  exact expect_congr rfl fun x _ => by simp

variable [Nonempty X]

theorem dens_nn (s : Finset X) : 0 ≤ density s := by unfold density; positivity

theorem dens_one (s : Finset X) : density s ≤ 1 := by
  rw [← mean_mem]
  exact expect_le univ_nonempty (fun _ _ => bit_le _)

theorem dens_mono {s t : Finset X} (h : s ⊆ t) : density s ≤ density t :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card h)) (by positivity)

def common (N : X → X → Prop) (x y : X) :=
  𝔼 z, bit (N x z) * bit (N y z)

def neighbours (N : X → X → Prop) (z : X) := univ.filter (fun x => N x z)

def badRow (N : X → X → Prop) (τ : ℝ) (z x : X) :=
  𝔼 y, bit (N y z) * bit (common N x y < τ)

def badPairs (N : X → X → Prop) (τ : ℝ) (z : X) :=
  𝔼 x, bit (N x z) * badRow N τ z x

variable {N : X → X → Prop} {τ σ δ : ℝ}

theorem bad_average (N : X → X → Prop) (ht : 0 ≤ τ) :
    (𝔼 z, badPairs N τ z) ≤ τ := by
  unfold badPairs badRow
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro x _
  simp only [mul_expect]
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro y _
  simp only [← mul_assoc, ← expect_mul]
  change common N x y * bit (common N x y < τ) ≤ τ
  unfold bit
  split
  · simpa using (show common N x y < τ from by assumption).le
  · simpa using ht

theorem good_neighbourhood (hn : σ ≤ 𝔼 x, 𝔼 z, bit (N x z))
    (hs : 0 < σ) (ht : 0 < τ) :
    ∃ z, σ/2 ≤ density (neighbours N z) ∧ badPairs N τ z ≤ 2*τ/σ := by
  let c := σ/(2*τ)
  have hc : 0 < c := by unfold c; positivity
  have hav : σ/2 ≤ 𝔼 z, (density (neighbours N z) - c*badPairs N τ z) := by
    rw [expect_sub_distrib, ← mul_expect]
    unfold neighbours
    simp only [← mean_test]
    rw [expect_comm]
    have he : c*τ = σ/2 := by unfold c; field_simp
    linarith [mul_le_mul_of_nonneg_left (bad_average N ht.le) hc.le]
  obtain ⟨z,_,hz⟩ := exists_le_of_le_expect univ_nonempty hav
  have hnn : 0 ≤ badPairs N τ z :=
    expect_nonneg fun _ _ => mul_nonneg (bit_nn _) (expect_nonneg fun _ _ =>
      mul_nonneg (bit_nn _) (bit_nn _))
  refine ⟨z,by linarith [mul_nonneg hc.le hnn],?_⟩
  apply le_of_mul_le_mul_left _ hc
  rw [show c*(2*τ/σ)=1 by unfold c; field_simp]
  linarith [dens_one (neighbours N z)]

def Core (N : X → X → Prop) (σ δ τ : ℝ) (A : Finset X) : Prop :=
  σ/4 ≤ density A ∧
    ∀ x ∈ A, density (A.filter fun y => common N x y < τ) ≤ δ*density A

theorem find_core (hn : σ ≤ 𝔼 x, 𝔼 z, bit (N x z))
    (hs : 0 < σ) (hd : 0 < δ) (ht : τ = δ*σ^3/128) :
    ∃ A, Core N σ δ τ A ∧ ∀ x ∈ A, ∃ z, N x z := by
  obtain ⟨z,hz,hbad⟩ := good_neighbourhood hn hs (show 0 < τ by rw [ht]; positivity)
  let B := neighbours N z
  let c := δ*(σ/4)
  let A := B.filter fun x => badRow N τ z x ≤ c
  have hcut : c*(density B - density A) ≤ badPairs N τ z := by
    rw [← mean_mem,← mean_mem,← expect_sub_distrib,mul_expect]
    apply expect_le_expect
    intro x _
    have he : x ∈ B ↔ N x z := by simp [B,neighbours]
    have hnn : 0 ≤ badRow N τ z x := expect_nonneg fun _ _ =>
      mul_nonneg (bit_nn _) (bit_nn _)
    by_cases hx : N x z
    · by_cases hr : badRow N τ z x ≤ c
      · simpa [bit,A,he,hx,hr] using hnn
      · simpa [bit,A,he,hx,hr] using (not_le.mp hr).le
    · simp [A,he,hx,bit]
  have ha : σ/4 ≤ density A := by
    have hc : 0 < c := by unfold c; positivity
    apply le_of_mul_le_mul_left _ hc
    have he : 2*τ/σ = c*(σ/16) := by rw [ht]; unfold c; field_simp; ring
    rw [he] at hbad
    change σ/2 ≤ density B at hz
    linarith [mul_le_mul_of_nonneg_left hz hc.le,mul_pos hc hs]
  refine ⟨A,⟨ha,?_⟩,fun x hx => ⟨z,(mem_filter.mp (mem_filter.mp hx).1).2⟩⟩
  intro x hx
  have hr := (mem_filter.mp hx).2
  apply le_trans _ (hr.trans (mul_le_mul_of_nonneg_left ha hd.le))
  rw [← mean_filter]
  apply expect_le_expect
  intro y _
  apply mul_le_mul_of_nonneg_right _ (bit_nn _)
  by_cases hy : y ∈ A
  · have hn' : N y z := (mem_filter.mp (mem_filter.mp hy).1).2
    simp [bit,hy,hn']
  · simpa [bit,hy] using bit_nn (N y z)

#print axioms find_core
end Scales.Double.Transfer
