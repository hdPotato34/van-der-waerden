import LCRadix
import LRAsymptotic

/-! Unconditional finite multicolour conclusions. The last theorem
applies to every forcing length, in particular the least one. -/
namespace Scales.Convolution.Num
open Real

theorem prime_colours {j k r : ℕ} (hj : 65536 ≤ j) (hlarge : K j ≤ k) (hr : 2 ≤ r) :
    ∃ p : ℕ, Nat.Prime p ∧ k < p ∧
      (1-36/(j:ℝ))*optDepth k r*(logArea k r - optDepth k r ^ 2 / 2) ≤
        log (log (p:ℝ)) / log 2 ∧
      ∃ χ : ℕ → Fin r, PeriodicAvoids p k r χ ∧ Avoids p k r (fun x => χ x.val) :=
  quantitative_of_coded hj hlarge hr all_radix_coded

theorem all_colours (ε : ℝ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k r : ℕ, k₀ ≤ k → 2 ≤ r →
      ∃ p : ℕ, Nat.Prime p ∧ k < p ∧
        (1-ε)*optDepth k r*(logArea k r - optDepth k r ^ 2 / 2) ≤
          log (log (p:ℝ)) / log 2 ∧
        ∃ χ : ℕ → Fin r, PeriodicAvoids p k r χ ∧ Avoids p k r (fun x => χ x.val) :=
  asymptotic_of_coded all_radix_coded ε hε

def Forces (r k N : ℕ) : Prop :=
  ∀ χ : Fin N → Fin r, ∃ a d : ℕ, 0 < d ∧ a+(k-1)*d < N ∧
    ∃ b : Fin r, ∀ j < k, ∀ hj : a+j*d < N, χ ⟨a+j*d,hj⟩ = b

theorem after_cycle {r k p N : ℕ} {χ : ℕ → Fin r}
    (hf : Forces r k N) (ha : Avoids p k r (fun x => χ x.val)) : p < N := by
  by_contra! h
  obtain ⟨a,d,hd,hfit,c,hc⟩ := hf (fun x => χ x.val)
  obtain ⟨j,hj,_,hne⟩ := ha a d hd (hfit.trans_le h) c
  have hj' := (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : j ≤ k-1)) a).trans_lt hfit
  exact hne (hc j hj hj')

theorem lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k r N : ℕ, k₀ ≤ k → 2 ≤ r → Forces r k N →
      (1-ε)*optDepth k r*(logArea k r - optDepth k r ^ 2 / 2) <
        log (log (N:ℝ)) / log 2 := by
  obtain ⟨k₀,h⟩ := all_colours ε hε
  refine ⟨k₀,fun k r N hk hr hf => ?_⟩
  obtain ⟨p,hp,_,hl,χ,_,ha⟩ := h k r hk hr
  have h₁ : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h₂ : (p:ℝ) < (N:ℝ) := by exact_mod_cast after_cycle hf ha
  exact hl.trans_lt (div_lt_div_of_pos_right
    (log_lt_log (log_pos h₁) (log_lt_log (by linarith) h₂)) log_two_pos)

#print axioms prime_colours
#print axioms all_colours
#print axioms lower_bound
end Scales.Convolution.Num
