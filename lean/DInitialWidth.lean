import DInitialArc

/-! Width for the zero-dimensional case. The number of bins per frequency
contains a factor for the size of a signed combination. -/
noncomputable section
namespace Scales.Double.Initial
open Scales.Upper Transfer Transport Delete Finset Real
open scoped Classical BigOperators

variable {p W r : ℕ} {X : ℝ}
local notation "F" => ZMod p

theorem width_zero [NeZero p] (hx : ((r:ℝ)+5)^2 ≤ X) (hp : X ≤ log p) :
    ∃ W : ℕ, 0 < W ∧ log p / X ≤ log W ∧ ((r+1)*W^2)^r * W ≤ p := by
  have hx0 : 0 < X := lt_of_lt_of_le (by positivity) hx
  let t := log p / X
  have ht : 1 ≤ t := (one_le_div hx0).mpr hp
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  let W := ⌈exp t⌉₊
  have hw : exp t ≤ (W:ℝ) := Nat.le_ceil _
  have hw' : 0 < (W:ℝ) := (exp_pos _).trans_le hw
  have hw0 : 0 < W := by exact_mod_cast hw'
  have hw1 : log W ≤ 2*t := by
    have hu : (W:ℝ) ≤ 2 * exp t := by
      linarith [Nat.ceil_lt_add_one (exp_pos t).le,one_le_exp_iff.mpr ht0,
        show (W:ℝ) = ⌈exp t⌉₊ by rfl]
    apply (log_le_log hw' hu).trans
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hb : log ((r:ℝ)+1) + 2*log W ≤ ((r:ℝ)+4)*t := by
    linarith [log_le_sub_one_of_pos (by positivity : 0 < (r:ℝ)+1),
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) r)]
  refine ⟨W,hw0,by simpa only [log_exp] using log_le_log (exp_pos _) hw,?_⟩
  have hpp : 0 < p := NeZero.pos _
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,
    log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat]
  calc
    _ ≤ (r:ℝ)*(((r:ℝ)+4)*t) + 2*t := add_le_add
      (mul_le_mul_of_nonneg_left hb (by positivity)) hw1
    _ ≤ X*t := by
      have he : (r:ℝ)*((r:ℝ)+4)+2 ≤ X := by
        linarith [Nat.cast_nonneg (α := ℝ) r]
      linarith only [mul_le_mul_of_nonneg_right he ht0]
    _ = log p := mul_div_cancel₀ _ hx0.ne'

theorem linear_arc [NeZero p] {Λ : Finset F} (h : DimLE Λ r) (hw : 0 < W) :
    ∃ v : ℕ, 0 < v ∧ v ≤ ((r+1)*W^2)^r ∧ LocalAffine.Arc Λ (1/(W:ℝ)^2) (v:F) := by
  let B := basis Λ
  let q := (r+1)*W^2
  have hq : 0 < q := by unfold q; positivity
  let e := Fintype.equivFin ↥B
  obtain ⟨v,hv,hv',hs⟩ := Return.linear hq
    (fun i => (((e.symm i).val.val : ℝ) / p))
  have hb : B.card ≤ r := rank_le h
  refine ⟨v,hv,hv'.trans (Nat.pow_le_pow_right hq (by simpa using hb)),?_⟩
  apply arc_span (fun _ => basis_spans Λ) (δ := 1/(q:ℝ)) (by positivity)
  · rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast Nat.mul_le_mul_right (W^2) (hb.trans (Nat.le_succ r))
  · intro x hx
    apply Quiet.of_near_mul
    simpa only [Equiv.symm_apply_apply] using hs (e ⟨x,hx⟩)

#print axioms width_zero
#print axioms linear_arc
end Scales.Double.Initial
