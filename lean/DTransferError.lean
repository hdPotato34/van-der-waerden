import DTransferPin
import DTransferStage

/-! Absorb the quiet reference value and the previous phase error into
one small representative at the new physical step. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Records Transport Transport.Walk Scales.Upper
open scoped Classical BigOperators

variable {n p U M K N W v e Q : ℕ} [NeZero U] [NeZero N]
  {L B L' β γ : ℝ} {R : Type} [Fintype R]

theorem error_bound (h : Reduction n Q W U M K L B γ β L') (he : 1 ≤ e) (hN : e*W ≤ N) :
    exp B*(1/(W:ℝ)^6) + e*(exp B*(1/(N:ℝ)^4)) ≤ 1/(U:ℝ)^4 := by
  have hu : 1 ≤ (U:ℝ) := by exact_mod_cast (NeZero.pos U)
  have hU : (U:ℝ)^2 ≤ W := by exact_mod_cast h.width
  have hw : 1 ≤ (W:ℝ) := (one_le_pow₀ hu).trans hU
  have hw' : 0 < (W:ℝ) := zero_lt_one.trans_le hw
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have he' : 1 ≤ (e:ℝ) := by exact_mod_cast he
  have hN' : (e:ℝ)*W ≤ N := by exact_mod_cast hN
  have he4 : e*(W:ℝ)^4 ≤ (N:ℝ)^4 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hN' 4)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ he' (by decide)) (by positivity)
  have hu4 : (U:ℝ)^4 ≤ (W:ℝ)^2 := by
    rw [show 4 = 2*2 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hU _
  calc
    _ ≤ exp B*(1/(W:ℝ)^4) + exp B*(1/(W:ℝ)^4) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ hw (by decide))) (exp_pos _).le
      · rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
        exact he4
    _ ≤ 1/(W:ℝ)^2 := by
      field_simp
      nlinarith [h.error]
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) hu4

variable {d : Description n p R} {s : ℕ} {P : R → R → ℤ}

omit [Fintype R] in
theorem quiet_eval (h : d.Valid v L s) {y : Fin n → ZMod p}
    (hsmall : ∀ f ∈ d.nodes, Quiet ((v:ZMod p)*(e:ZMod p)*f.val y) (1/(W:ℝ)^6)) (j : R) :
    Quiet ((↑(v*e):ZMod p)*d.eval y j) (exp L*(1/(W:ℝ)^6)) := by
  rw [Nat.cast_mul]
  exact h.rows.small (e := fun f => f.val.val y) (v := (v:ZMod p)*(e:ZMod p))
    (fun f => hsmall _ (h.sub f.property)) (by positivity) j

theorem absorb {A : Type} [Fintype A] {u : A → ZMod p} {V F : R → ZMod p}
    {x y : Fin n → ZMod p} (h : Reduction n Q W U M K L B γ β L')
    (he : 1 ≤ e) (hN : e*W ≤ N) (hl : B ≤ L')
    (hv : d.Valid v L s) (hp : Rows P (exp B/exp L))
    (hi : IdentityAt (v:ZMod p) (exp B) (exp B*(1/(N:ℝ)^4)) V (mv P (d.eval x)) u)
    (ht : mv P (d.eval x) = F + mv P (d.eval y))
    (hs : ∀ f ∈ d.nodes, Quiet ((v:ZMod p)*(e:ZMod p)*f.val y) (1/(W:ℝ)^6)) :
    IdentityAt (↑(v*e):ZMod p) (exp L') (1/(U:ℝ)^4) V F u := by
  obtain ⟨C,err,hC,he',heq⟩ := hi
  refine ⟨C,mv P (d.eval y) + err,hC.mono (exp_le_exp.mpr hl),?_,?_⟩
  · intro i
    have hq := hp.small (v := (↑(v*e):ZMod p)) (e := d.eval y) (quiet_eval hv hs)
      (by positivity) i
    rw [← mul_assoc,div_mul_cancel₀ _ (exp_pos _).ne'] at hq
    have hh : Quiet ((↑(v*e):ZMod p)*err i) (e*(exp B*(1/(N:ℝ)^4))) := by
      rw [Nat.cast_mul,mul_comm (v:ZMod p),mul_assoc]
      exact Quiet.scale (he' i) e
    rw [Transport.Small,Pi.add_apply,mul_add]
    exact (Quiet.add hq hh).mono (error_bound h he hN)
  · rw [heq,ht]
    ac_rfl

#print axioms absorb
end Scales.Double.Transfer
