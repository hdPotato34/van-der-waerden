import DGuardShift

/-! Regular radii by geometric growth instead of a loss proportional
to the inverse volume of the Bohr set. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper LocalAffine BohrGeometry Finset
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)} {ρ ζ : ℝ}
local notation "F" => ZMod p

theorem ball_add {d c : F} (hd : d ∈ ball S ρ) (hc : c ∈ ball S ζ) :
    d+c ∈ ball S (ρ+ζ) := by
  apply mem_ball.mpr
  intro r hr
  obtain ⟨a,ha,ha'⟩ := mem_ball.mp hd r hr
  obtain ⟨b,hb,hb'⟩ := mem_ball.mp hc r hr
  exact ⟨a+b,by rw [Int.cast_add,ha,hb,mul_add],by
    rw [Int.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add ha' hb')⟩

theorem ball_mono (h : ρ ≤ ζ) : ball S ρ ⊆ ball S ζ := by
  intro d hd
  apply mem_ball.mpr
  intro r hr
  obtain ⟨a,ha,ha'⟩ := mem_ball.mp hd r hr
  exact ⟨a,ha,ha'.trans (mul_le_mul_of_nonneg_right h (by positivity))⟩

theorem slow_overlap (hρ : 0 ≤ ρ) (hζ : 0 ≤ ζ)
    (h : 7 * (ball S (ρ+ζ)).card ≤ 8 * (ball S ρ).card) :
    Overlap (ball S (ρ+ζ)) (ball S ζ) := by
  refine ⟨⟨0,zero_mem _ (by positivity)⟩,zero_mem _ hζ,?_⟩
  intro c hc
  have hm : lost (ball S (ρ+ζ)) (ball S (ρ+ζ)) c ⊆
      ball S (ρ+ζ) \ ball S ρ := by
    intro d hd
    exact mem_sdiff.mpr ⟨(mem_filter.mp hd).1,
      fun hm => (mem_filter.mp hd).2 (ball_add hm hc)⟩
  have he := card_sdiff_add_card_eq_card (ball_mono (S := S) (le_add_of_nonneg_right hζ)
    (ρ := ρ))
  have := card_le_card hm
  omega

theorem growth (f : ℕ → ℕ) (J : ℕ) (h : ∀ j < J, 8*f j < 7*f (j+1)) :
    (8/7:ℝ)^J * f 0 ≤ f J := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hj : 8*(f J:ℝ) < 7*f (J+1) := by exact_mod_cast h J (Nat.lt_succ_self J)
    rw [pow_succ',mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left
      (ih (fun j h' => h j (by omega))) (by norm_num : (0:ℝ) ≤ 8/7))
    linarith

/-- For N ≥ 2/ρ the smaller ball has density at least N^(-rank).
J steps suffice once their hypothetical growth factor exceeds that loss. -/
theorem regular {N J : ℕ} (hρ : 0 < ρ) (hζ : 0 ≤ ζ) (hN : 0 < N)
    (hn : 1 ≤ ρ/2 * N) (hj : (N:ℝ)^S.card < (8/7:ℝ)^J)
    (hw : (J:ℝ)*ζ ≤ ρ/2) :
    ∃ B ⊆ ball S ρ, Overlap B (ball S ζ) := by
  let r := fun j : ℕ => ρ/2+j*ζ
  let f := fun j => (ball S (r j)).card
  have he (j : ℕ) : r (j+1) = r j + ζ := by unfold r; push_cast; ring
  by_cases hs : ∃ j < J, 7*f (j+1) ≤ 8*f j
  · obtain ⟨j,hj',hc⟩ := hs
    unfold f at hc
    rw [he] at hc
    refine ⟨_,ball_mono ?_,slow_overlap (by unfold r; positivity) hζ hc⟩
    rw [← he]
    have hu : ((j+1:ℕ):ℝ) ≤ J := by exact_mod_cast hj'
    unfold r
    linarith only [hw,mul_le_mul_of_nonneg_right hu hζ]
  push Not at hs
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hf : (p:ℝ) ≤ (f 0:ℝ)*N^S.card := by
    have hr : r 0 = ρ/2 := by simp [r]
    unfold f
    rw [hr]
    exact_mod_cast size S hN hn
  have hpos := pos_of_mul_pos_left (hp.trans_le hf) (by positivity)
  have hl : (f J:ℝ) ≤ p := by exact_mod_cast (card_le_univ _).trans_eq (ZMod.card p)
  have hx := mul_lt_mul_of_pos_right hj hpos
  rw [mul_comm _ (f 0:ℝ)] at hx
  exact (not_lt_of_ge ((growth f J hs).trans (hl.trans hf)) hx).elim

end Scales.Double.Guard
