import DEntInterpolate

/-!
# From quiet guard values to affine restrictions
-/

noncomputable section
namespace Scales.Double.Records
open Finset Function Scales.Upper Real
open scoped Classical BigOperators

variable {p : ℕ} {I J : Type} [DecidableEq I] [DecidableEq J]
local notation "F" => ZMod p
open Scales.Upper.Boxes
variable [Fintype I] [Fact p.Prime]
variable {B : Box I p} {D : Domain I p} {δ : ℝ}

variable {S : Finset (Node I p)} {v : ZMod p} {L : ℝ} {f : Node I p}
  {W m : ℕ}

def Good (v : F) (S : Finset (Node I p)) (k : ℕ) (W : ℕ) (x : I → F) :=
  ∀ f ∈ S, f.axes.card < k → Quiet (v*f.val x) (1/(W:ℝ)^6)

def Sized (B : Box I p) (W : ℕ) :=
  ∀ i, W ≤ B.m i ∧ B.m i < 2*W

omit [DecidableEq I] [Fintype I] [Fact p.Prime] in
theorem stride_ne [NeZero p] (B : Box I p) (i : I) (h : 2 ≤ B.m i) : (B.v:F) ≠ 0 := by
  have hb := B.bound i 1 h
  rw [mul_one] at hb
  intro hz
  have he := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt (by omega : B.v < p), ZMod.val_zero] at he
  exact B.hv.ne' he

theorem guard_precision (hW : 2 ≤ W) (hL : 2*exp L ≤ (W:ℝ)) (hm : 0 < m) (h : m < 2*W) :
    1/(W:ℝ)^6 ≤ exp (-L)/m := by
  have hw : 1 ≤ (W:ℝ) := by exact_mod_cast (show 1 ≤ W by omega)
  have hm' : (m:ℝ) ≤ 2*W := by exact_mod_cast h.le
  rw [exp_neg, ← one_div, div_div]
  apply one_div_le_one_div_of_le (by positivity)
  apply le_trans _ (pow_le_pow_right₀ hw (by decide : (2:ℕ) ≤ 6))
  nlinarith [mul_le_mul_of_nonneg_left hm' (exp_pos L).le,
      mul_le_mul_of_nonneg_left hL (by positivity : (0:ℝ) ≤ W)]

theorem ready (h : Certified v L D S) (hs : Sized B W) (hW : 2 ≤ W)
    (hL : 2*exp L ≤ (W:ℝ)) (hg : ∀ x, D x → Good (v*(B.v:F)) S m W x)
    (hf : f ∈ S) (hfm : f.axes.card ≤ m) :
    Fits B D univ f.val := by
  constructor
  · intro x hx y hy he
    exact h.dep f hf _ hx _ hy fun i _ => he i (mem_univ _)
  intro i _ x hx
  by_cases hi : i ∈ f.axes
  · have hl := hW.trans (hs i).1
    have hq (g : Node I p) (hg' : g ∈ S) (hsub : g.axes ⊆ f.axes.erase i) :
        Quiet (v*(B.v:F)*g.val x) (exp (-L)/(B.m i:ℝ)) :=
      (hg x hx g hg' ((card_le_card hsub).trans_lt
        ((card_erase_lt_of_mem hi).trans_le hfm))).mono
        (guard_precision hW hL (B.hm i) (hs i).2)
    obtain ⟨a,b,hab⟩ := h.guard f hf i hi x hx (B.r i) B.v _ hl hq
    refine ⟨a-b*(B.v:F)⁻¹*(B.r i:F), b*(B.v:F)⁻¹, ?_⟩
    intro t ht hdt
    obtain ⟨j,hj,rfl⟩ := (B.mem_axis _ _).mp ht
    push_cast at hdt ⊢
    rw [hab j hj hdt]
    have he := mul_inv (stride_ne B i hl)
    calc
      _ = a + b*(j:F)*((B.v:F)*(B.v:F)⁻¹) := by rw [he,mul_one]
      _ = _ := by ring
  refine ⟨f.val x,0,fun t _ hdt => ?_⟩
  rw [(h.dep _ hf).off hi hx hdt, zero_mul, add_zero]

end Scales.Double.Records
