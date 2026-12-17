import LinearReturn
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp

/-! Pigeonhole the denominators from a family of short exponential sums,
then remove one differencing variable using the linear return estimate. -/

namespace Scales.Upper.Weyl
open Finset

private theorem common_denominator {S : Finset ℕ} {H M : ℝ}
    (hH : 4 ≤ H) (hM : 0 < M) (hs : (2/H)*M ≤ (S.card : ℝ))
    (q : ℕ → ℕ) (hq : ∀ x ∈ S, (q x : ℝ) ≤ H) :
    ∃ i ∈ S.image q, (1/H^2)*M ≤ ((S.filter fun x => q x = i).card : ℝ) := by
  have hh : 0 < H := by linarith
  have hn : S.Nonempty := card_pos.mp (by
    exact_mod_cast (show (0:ℝ) < S.card from lt_of_lt_of_le (by positivity) hs))
  have hu : ((S.image q).card : ℝ) ≤ 2*H := by
    have hsub : S.image q ⊆ range (⌊H⌋₊ + 1) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hq x hx)))
    have h : ((S.image q).card : ℝ) ≤ (⌊H⌋₊ + 1 : ℕ) := by
      exact_mod_cast (card_le_card hsub).trans_eq (card_range _)
    push_cast at h
    linarith [Nat.floor_le hh.le]
  let F := fun a => (S.filter fun x => q x = a).card
  obtain ⟨i,hi,hm⟩ := (S.image q).exists_max_image F (hn.image q)
  have hmax : S.card ≤ (S.image q).card * F i := calc
    _ = ∑ a ∈ S.image q, F a := card_eq_sum_card_image q S
    _ ≤ ∑ _a ∈ S.image q, F i := sum_le_sum hm
    _ = _ := by rw [sum_const, smul_eq_mul]
  have hc : (S.card : ℝ) ≤ (S.image q).card * (F i : ℝ) := by exact_mod_cast hmax
  refine ⟨i,hi,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 2*H by positivity)
  rw [show 2*H*(1/H^2*M) = (2/H)*M by field_simp]
  exact hs.trans (hc.trans (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)))

theorem remove_shift {S : Finset ℕ} {H θ : ℝ} {k M : ℕ}
    (hk : 1 ≤ k) (hH : 4 ≤ H) (hM : H^8 ≤ (M:ℝ))
    (hs : (2/H)*M ≤ (S.card : ℝ)) (hsub : S ⊆ range M)
    (hhit : ∀ x ∈ S, ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ H ∧
      ∃ a : ℤ, |(q:ℝ)*(θ*x) - a| ≤ H/(M:ℝ)^k) :
    ∃ l : ℕ, 1 ≤ l ∧ (l : ℝ) ≤ H^5 ∧
      ∃ a : ℤ, |(l:ℝ)*θ - a| ≤ H^5/(M:ℝ)^(k+1) := by
  have hh : 0 < H := by linarith
  have hm : (1:ℝ) ≤ M := (one_le_pow₀ (by linarith : 1 ≤ H)).trans hM
  have hm0 : (0:ℝ) < M := zero_lt_one.trans_le hm
  have h2 : 16 ≤ H^2 := by nlinarith
  have hp (i : ℕ) (hi : i ≤ 8) : H^i ≤ (M:ℝ) :=
    (pow_le_pow_right₀ (by linarith) hi).trans hM
  have halpha : 4 ≤ (1/H^2)*(M:ℝ) := by
    rw [← one_mul (4:ℝ), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith only [hp 4 (by decide), mul_le_mul_of_nonneg_right h2 (sq_nonneg H), sq_nonneg H]
  have he : H/(M:ℝ)^k ≤ (1/H^2)/16 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 := hp 5 (by decide)
    have hpow : (M:ℝ) ≤ (M:ℝ)^k := by simpa using pow_le_pow_right₀ hm hk
    linarith only [hpow,h5,mul_le_mul_of_nonneg_right h2 (pow_nonneg hh.le 3)]
  choose! q hq1 hq2 hq3 using hhit
  obtain ⟨i,hi,hc⟩ := common_denominator hH hm0 hs q hq2
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  let T := S.filter fun y => q y = q x
  let U := T.image (fun y : ℕ => (y : ℤ))
  have hu : 1/H^2*(M:ℝ) ≤ U.card := by
    rw [show U.card = T.card from card_image_of_injective T Nat.cast_injective]
    exact hc
  have hspan : ∀ a ∈ U, ∀ b ∈ U, |(a:ℝ) - b| ≤ M := by
    intro a ha b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    have hu' : (u:ℝ) < M := by exact_mod_cast mem_range.mp (hsub (mem_filter.mp hu).1)
    have hv' : (v:ℝ) < M := by exact_mod_cast mem_range.mp (hsub (mem_filter.mp hv).1)
    push_cast
    exact abs_sub_le_iff.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) v],
      by linarith [Nat.cast_nonneg (α:=ℝ) u]⟩
  have hnear : ∀ a ∈ U, ∃ b : ℤ, |((q x:ℝ)*θ)*a - b| ≤ H/(M:ℝ)^k := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨hu,heq⟩ := mem_filter.mp hu
    rw [← heq, Int.cast_natCast, mul_assoc]
    exact hq3 u hu
  obtain ⟨d,hd,hd',a,ha⟩ := linear_return U (by positivity) halpha he hu hspan hnear
  have h5 : 16*H^3 ≤ H^5 := by
    calc
      _ ≤ H^2 * H^3 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = H^5 := by ring
  refine ⟨d*q x, Nat.mul_pos hd (hq1 x hx), ?_, a, ?_⟩
  · rw [Nat.cast_mul]
    calc
      _ ≤ (2/(1/H^2))*H := mul_le_mul hd' (hq2 x hx) (by positivity) (by positivity)
      _ ≤ 16*H^3 := by rw [div_div_eq_mul_div, div_one]; linarith [pow_pos hh 3]
      _ ≤ _ := h5
  · rw [Nat.cast_mul, mul_assoc]
    apply ha.trans
    rw [show 16*(H/(M:ℝ)^k)/(1/H^2*M) = 16*H^3/(M:ℝ)^(k+1) by rw [pow_succ _ k]; field_simp]
    exact div_le_div_of_nonneg_right h5 (by positivity)

#print axioms remove_shift

end Scales.Upper.Weyl
