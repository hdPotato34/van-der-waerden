import LRColour
import LRBudget
import LLOrbit

/-! Compose the word count, multiplicity and strict support bound. -/
noncomputable section
namespace Scales.Convolution.Num
open Real

variable {u t k r p : ℕ}

def PeriodicAvoids (p k r : ℕ) (χ : ℕ → Fin r) : Prop :=
  (∀ a, χ (a%p) = χ a) ∧
  ∀ a d : ℕ, 0 < d → d < p → ∀ z : Fin r, ∃ i : Fin k, χ (a+i.val*d) ≠ z

def Avoids (p k r : ℕ) (χ : Fin p → Fin r) : Prop :=
  ∀ a d : ℕ, 0 < d → a+(k-1)*d < p → ∀ z : Fin r,
    ∃ j < k, ∃ hj : a+j*d < p, χ ⟨a+j*d,hj⟩ ≠ z

theorem restriction (hk : 2 ≤ k) {χ : ℕ → Fin r} (h : PeriodicAvoids p k r χ) :
    Avoids p k r (fun x => χ x.val) := by
  intro a d hd hfit z
  have h1 : d ≤ (k-1)*d := Nat.le_mul_of_pos_left d (by omega)
  obtain ⟨i,hi⟩ := h.2 a d hd (by omega) z
  have hj := (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : i.val ≤ k-1)) a).trans_lt hfit
  exact ⟨i.val,i.isLt,hj,hi⟩

def CodedRadix (u t k p : ℕ) [NeZero (D u t)] : Prop :=
  Pinning.Coded (fun a : ℕ × ℕ => fun i : Fin k =>
    radixLabel (n u) (D u t) (b u t) (B u t) (H u t) t (T u) p (a.1+i.val*a.2 : ℕ))
    (cost k (m u t) (B u t) (H u t) (w u) t)

theorem cycle_of_coded [NeZero (D u t)] (hu : 65536 ≤ u) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hband : band u k r) (ht : t ≤ 2*u^4) (htk : 2*2^t ≤ k)
    (hp : Nat.Prime p) (hkp : k ≤ p) (hsize : p ≤ Q u t^(b u t^n u))
    (hc : CodedRadix u t k p) :
    ∃ χ : ℕ → Fin r, PeriodicAvoids p k r χ := by
  let F := fun a : ℕ => radixLabel (n u) (D u t) (b u t) (B u t) (H u t) t (T u) p a
  let W := fun a : ℕ × ℕ => fun i : Fin k => F (a.1+i.val*a.2)
  obtain ⟨f,hf⟩ := colour_words W hc (d := 2^t) (by positivity) hr
    (colour_budget hu hk hr hband ht htk)
  refine ⟨fun a => f (F a), ?_, ?_⟩
  · intro a
    exact congrArg f (radixLabel_mod_nat _ _ _ _ _ _ _ hp.pos a)
  · intro a d hd hdp z
    refine hf (a,d) ?_ z
    intro J he
    exact radix_ordinary (N := D u t) (H := H u t) (T := T u)
      hk (n_pos hu) (b_lower hu ht) (depth_le_b hu ht) (le_refl _) (le_refl _)
      (k_power (hband.upper hr)) (grid_power hu ht) (width_power hu ht) (D_power hu ht)
      hp hkp hsize a d hd hdp J he

#print axioms cycle_of_coded
end Scales.Convolution.Num
