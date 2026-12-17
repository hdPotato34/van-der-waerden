import MaskConstants
import MaskTarget

/-! A common Fejér product that retains the selected graph in many rows. -/
noncomputable section
namespace Scales.Upper.Mask
open Finset
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [Nonempty I]
local notation "F" => ZMod p

private theorem fraction {f : I → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : 2*b ≤ 𝔼 i, f i)
    (hf : ∀ i, f i ≤ 1) :
    ∃ S : Finset I, b ≤ S.card / (Fintype.card I:ℝ) ∧ ∀ i ∈ S, b ≤ f i := by
  let S := univ.filter (fun i => b ≤ f i)
  refine ⟨S, ?_, fun i hi => (mem_filter.mp hi).2⟩
  have he (i : I) : f i ≤ b + if b ≤ f i then (1:ℝ) else 0 := by
    split
    · linarith [hf i]
    · rename_i hi
      linarith
  have hs := h.trans (expect_le_expect fun i _ => he i)
  rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
    sum_boole] at hs
  change _ ≤ (univ.filter (fun i => b ≤ f i)).card / (Fintype.card I:ℝ)
  linarith

def retained (X Y W : F → F → ℝ) (b : ℝ) :=
  b ≤ (𝔼 x, ∑ r, Y x r * W x r) ∧
    D8 (applyMask X W) ≤ (1/2^100) * R8 (applyMask Y W)

private theorem trials {X Y : I → F → F → ℝ} (hX : ∀ i, Row (X i)) (hY : ∀ i, Row (Y i))
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hp : 1/(a/2)^15000 ≤ (p:ℝ))
    (hr : a^128 ≤ 𝔼 i, R8 (Y i)) :
    ∃ (u : ℕ) (s : Fin u → F × F) (S : Finset I),
      (a/2)^15000 ≤ S.card / (Fintype.card I:ℝ) ∧
      ∀ i ∈ S, retained (X i) (Y i) (mask s) ((a/2)^15000) := by
  obtain ⟨hp', u, hu, hb, he⟩ := parameters ha ha' hp
  let R (s : Fin u → F × F) (i : I) := R8 (applyMask (Y i) (mask s))
  let D (s : Fin u → F × F) (i : I) := D8 (applyMask (X i) (mask s))
  have he0 : 0 ≤ eta := by unfold eta; positivity
  have he1 : eta ≤ 1 := by unfold eta; norm_num
  have hb0 : 0 ≤ base^u := by unfold base; positivity
  have hR : 4*base^u ≤ eta * 𝔼 s, 𝔼 i, R s i := by
    rw [expect_comm]
    calc
      _ ≤ (eta * a^128 * (3/2)^u) * base^u := mul_le_mul_of_nonneg_right hu hb0
      _ = eta * (((3/2) * base)^u * a^128) := by rw [mul_pow]; ring
      _ ≤ eta * (((3/2) * base)^u * 𝔼 i, R8 (Y i)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr
          (by unfold base; positivity)) he0
      _ ≤ _ := by
        rw [mul_expect _ _ (((3/2:ℝ) * base)^u)]
        apply mul_le_mul_of_nonneg_left _ he0
        apply expect_le_expect
        intro i _
        exact good_avg (hY i) u
  have hD : (𝔼 s, 𝔼 i, D s i) ≤ base^u + base^u := by
    rw [expect_comm]
    exact expect_le univ_nonempty fun i _ => (bad_avg hp' (hX i) u).trans (by gcongr)
  have hh : 2*base^u ≤ 𝔼 s, 𝔼 i, (eta * R s i - D s i) := by
    simp only [expect_sub_distrib, ← mul_expect]
    linarith only [hR,hD]
  obtain ⟨s, _, hs⟩ := exists_le_of_le_expect univ_nonempty hh
  have hRD (i : I) : eta * R s i - D s i ≤ R s i := by
    have hdn : 0 ≤ D s i := D8_nn ((hX i).multiply (mask_bounds s)).1
    have hrn : 0 ≤ R s i := R8_nn ((hY i).multiply (mask_bounds s)).1
    exact (sub_le_self _ hdn).trans (mul_le_of_le_one_left hrn he1)
  obtain ⟨S, hS, hi⟩ := fraction hb0 hs (fun i => (hRD i).trans
    ((R8_le ((hY i).multiply (mask_bounds s))).trans
      (expect_le univ_nonempty fun x _ => ((hY i).multiply (mask_bounds s)).2 x)))
  refine ⟨u, s, S, hb.trans hS, ?_⟩
  intro i h
  exact ⟨((hb.trans (hi i h)).trans (hRD i)).trans (R8_le ((hY i).multiply (mask_bounds s))),
    sub_nonneg.mp (hb0.trans (hi i h))⟩

set_option maxHeartbeats 500000 in
theorem common {τ γ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hp : 1/(τ*γ/2)^15000 ≤ (p:ℝ))
    (X : I → F → F → ℝ) (ψ : I → F → F) (w : I → F → ℝ)
    (hX : ∀ i, Row (X i)) (hw : ∀ i x, 0 ≤ w i x ∧ w i x ≤ X i x (ψ i x))
    (hd : τ * γ^2 ≤ 𝔼 i, 𝔼 x, w i x)
    (hprod : ∀ i, γ^8 * (𝔼 t, w i t)^4 ≤ 𝔼 a, 𝔼 b, 𝔼 c,
      if ψ i a + ψ i b = ψ i c + ψ i (a+b-c)
        then w i a * w i b * w i c * w i (a+b-c) else 0) :
    ∃ (u : ℕ) (s : Fin u → F × F) (S : Finset I),
      Small (mask s) ∧ (τ*γ/2)^15000 ≤ S.card/(Fintype.card I:ℝ) ∧
      ∀ i ∈ S, retained (X i) (onGraph (ψ i) (w i)) (mask s) ((τ*γ/2)^15000) := by
  have h1 (i x) : 0 ≤ w i x ∧ w i x ≤ 1 := by
    refine ⟨(hw i x).1, (hw i x).2.trans ?_⟩
    exact (single_le_sum (fun r _ => (hX i).1 x r) (mem_univ _)).trans ((hX i).2 x)
  have hY (i) : Row (onGraph (ψ i) (w i)) := by
    constructor
    · intro x r
      unfold onGraph
      split
      · exact (h1 i x).1
      · exact le_rfl
    · intro x
      simpa [onGraph] using (h1 i x).2
  have hm := mean_dyadic (fun i => 𝔼 x, w i x) 5
  rw [show (2:ℕ)^5 = 32 by decide] at hm
  have hR : (τ*γ)^128 ≤ 𝔼 i, R8 (onGraph (ψ i) (w i)) := by
    calc
      _ ≤ γ^64 * (τ * γ^2)^32 := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_left_comm, ← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le ht' (by decide)) (by positivity)
      _ ≤ γ^64 * (𝔼 i, 𝔼 x, w i x)^32 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd _) (by positivity)
      _ ≤ γ^64 * 𝔼 i, (𝔼 x, w i x)^32 :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by
        rw [mul_expect]
        exact expect_le_expect fun i _ => lower (h1 i) (hprod i)
  obtain ⟨u,s,S,hS,hr⟩ := trials hX hY (mul_pos ht hg)
    ((mul_le_of_le_one_right ht.le hg').trans ht') hp hR
  exact ⟨u,s,S,small s,hS,hr⟩

#print axioms common
end Scales.Upper.Mask
