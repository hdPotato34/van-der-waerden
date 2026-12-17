import DInitialBase
import Quiet

/-! Phase bounds pulled back through each stage. The quantifiers on step
and width preserve all earlier approximations under later subdivisions. -/
noncomputable section
namespace Scales.Double.Initial
open Transfer Transport Finset Real
open scoped Classical BigOperators

variable {n p k H N j U e v W : ℕ} {R : Type}
local notation "F" => ZMod p
local notation "Pt" => Fin n → F
local notation "K" => Key (Fin n) F

def tol (L : ℝ) (j W : ℕ) := (1 + exp L)^j / (W:ℝ)^4

def Pending (d : Base n p k H R) (C : Menu (Fin n) F)
    (j v N : ℕ) (y : Pt) (L : ℝ) : Prop :=
  ∀ e W : ℕ, 0 < W → e*W ≤ N →
    (∀ a ∈ keys C, (free a).card < j →
      ∀ r, Small (↑(v*e) : F) (d.V a y r) (tol L j W)) →
    ∀ r, Small (↑(v*e) : F) (d.V (root n p) y r) (tol L (n+1) W)

variable {d : Base n p k H R} {C C' : Menu (Fin n) (ZMod p)} {L : ℝ} {y : Fin n → ZMod p}

theorem pending_start : Pending d C (n+1) v N y L := by
  intro e W hw he h
  apply h _ (root_mem C)
  exact Nat.lt_succ_of_le (by simpa using card_le_univ (free (root n p)))

theorem Pending.finish (h : Pending d C 0 v N y L) (hn : 0 < N) :
    ∀ r : R, Small (v : F) (d.V (root n p) y r) (tol L (n+1) N) := by
  simpa using h 1 N hn (by simp) (fun _ _ hj => absurd hj (Nat.not_lt_zero _))

private theorem rescale {x : F} (h : Small (v : F) x (1/(U:ℝ)^4))
    (hu : 0 < U) (hw : 0 < W) (he : e*W ≤ U) :
    Small (↑(v*e) : F) x (1/(W:ℝ)^4) := by
  have hq := Upper.Quiet.scale (x := (v:F)*x) h e
  rw [← mul_assoc,mul_comm (e:F),← Nat.cast_mul] at hq
  apply hq.mono
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have he4 : e ≤ e^4 := by
    by_cases h : e = 0
    · simp [h]
    exact Nat.le_self_pow (by decide) _
  exact_mod_cast (Nat.mul_le_mul_right (W^4) he4).trans
    (by rw [← mul_pow]; exact Nat.pow_le_pow_left he 4 : e^4 * W^4 ≤ U^4)

theorem reduce_identity {J : Type} [Fintype J] {f : R → F} {u : J → F}
    (h : IdentityAt (v : F) (exp L) (1/(U:ℝ)^4) f 0 u)
    (hU : 0 < U) (hw : 0 < W) (he : e*W ≤ U)
    (hs : ∀ i, Small (↑(v*e) : F) (u i) (tol L j W)) :
    ∀ r, Small (↑(v*e) : F) (f r) (tol L (j+1) W) := by
  obtain ⟨M,err,hM,herr,rfl⟩ := h
  intro r
  have hm := hM.small hs (by unfold tol; positivity) r
  have ht := rescale (herr r) hU hw he
  change Upper.Quiet ((↑(v*e):F) * ((0 + mv M u + err) r)) _
  simp only [zero_add,Pi.add_apply,mul_add]
  refine (Upper.Quiet.add hm ht).mono ?_
  have hs' : 1/(W:ℝ)^4 ≤ tol L j W := div_le_div_of_nonneg_right
    (one_le_pow₀ (by linarith [exp_pos L])) (by positivity)
  apply le_trans (add_le_add le_rfl hs')
  unfold tol
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem Pending.advance [Fintype R] (hp : Pending d C (j+1) v N y L)
    (hu : 0 < U) (he : e*U ≤ N)
    (hr : ∀ a ∈ keys C, IdentityAt (↑(v*e):F) (exp L) (1/(U:ℝ)^4)
      (d.V a y) 0 (column d.V C' a y)) :
    Pending d C' j (v*e) U y L := by
  intro e' W hw he' hs
  rw [mul_assoc]
  apply hp (e*e') W hw (by rw [mul_assoc]; exact (Nat.mul_le_mul_left _ he').trans he)
  intro a ha hj
  rw [← mul_assoc]
  apply reduce_identity (hr a ha) hu hw he'
  intro b
  obtain ⟨hb,hb'⟩ := mem_filter.mp b.1.property
  exact hs _ hb ((card_lt_card hb').trans_le (Nat.le_of_lt_succ hj)) b.2

#print axioms Pending.advance
end Scales.Double.Initial
