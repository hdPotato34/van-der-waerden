import LLDen

/-! Real lifts of a fractional polynomial on slots in a common bin. -/
noncomputable section
namespace Scales.Convolution
open Polynomial Finset
namespace Lift

variable {k b B H d : ℕ}

theorem base_ge (hb : 1 ≤ b) (hB : k^(100*b^2) ≤ B) : k ≤ B :=
  (Nat.le_self_pow (by positivity : 100*b^2 ≠ 0) _).trans hB

private theorem delta_small (hk : 2 ≤ k) (hb : 1 ≤ b) (hB : k^(100*b^2) ≤ B)
    (s : Finset (Fin k)) (hs : s.card ≤ b+2) :
    |delta s| * ((k:ℝ)+2) ≤ B := by
  have ht : (k:ℝ)+2 ≤ (k:ℝ)^2 := by
    have h : (2:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have he : (s.card-1)*s.card + 2 ≤ 100*b^2 := by
    have h : s.card ≤ 3*b := by omega
    have hm := Nat.mul_le_mul (show s.card-1 ≤ 3*b by omega) h
    nlinarith
  refine (mul_le_mul (delta_bound s) ht (by positivity) (by positivity)).trans ?_
  rw [← pow_add]
  exact_mod_cast ((Nat.pow_le_pow_right (by omega : 0 < k) he).trans hB)

private theorem exact_top (hk : 2 ≤ k) (hb : 1 ≤ b) (hB : k^(100*b^2) ≤ B) (hH : 2 ≤ H)
    (s : Finset (Fin k)) (hs : s.card ≤ b+2) (P Q : ℝ[X])
    (hp : P.natDegree < s.card) (hq : Q.natDegree < s.card)
    (hvals : ∀ i ∈ s, Q.eval (slot i) = Int.fract (P.eval (slot i)))
    (hsmall : |Q.coeff (s.card-1)| ≤ (k:ℝ)/(B:ℝ)^H)
    (hpt : |P.coeff (s.card-1)| ≤ 2/(B:ℝ)^2) :
    Q.coeff (s.card-1) = P.coeff (s.card-1) := by
  have hkB := base_ge hb hB
  have h1 : (1:ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have h0 : (0:ℝ) < B := by linarith
  obtain ⟨z, hz⟩ := delta_int s (P-Q) ((natDegree_sub_le _ _).trans_lt (max_lt hp hq))
    (fun i => ⌊P.eval (slot i)⌋) (by
      intro i hi
      rw [eval_sub, hvals i hi, Int.fract, sub_sub_cancel])
  rw [coeff_sub] at hz
  have ha : |(z:ℝ)| < 1 := by
    have hqs := hsmall.trans (div_le_div_of_nonneg_left (by positivity)
      (show (0:ℝ) < (B:ℝ)^2 by positivity) (pow_le_pow_right₀ h1.le hH))
    rw [← hz, abs_mul, abs_sub_comm]
    calc
      _ ≤ |delta s| * ((k:ℝ)/(B:ℝ)^2 + 2/(B:ℝ)^2) :=
        mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hqs hpt)) (abs_nonneg _)
      _ < 1 := by
        rw [← add_div, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul]
        exact (delta_small hk hb hB s hs).trans_lt (by nlinarith)
  have he : z = 0 := by
    by_contra h
    exact (not_le.mpr ha) (by exact_mod_cast Int.one_le_abs h)
  rw [he, Int.cast_zero] at hz
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (delta_ne s))).symm

private theorem fit_nodes (hk : 2 ≤ k) (hb : 1 ≤ b) (hB : k^(100*b^2) ≤ B) (hH : 2 ≤ H)
    (s : Finset (Fin k)) (hs : s.card = d+1) (hd : 1 ≤ d) (hdb : d ≤ b+1)
    (f : Fin k → ℝ) (P : ℝ[X]) (hp : P.natDegree ≤ d)
    (hf : ∀ i ∈ s, f i = Int.fract (P.eval (slot i)))
    (hr : ∀ i ∈ s, ∀ j ∈ s, ⌊(B:ℝ)^H*f i⌋ = ⌊(B:ℝ)^H*f j⌋) :
    ∃ Q : ℝ[X], Q.natDegree ≤ d ∧ (∀ i ∈ s, Q.eval (slot i) = f i) ∧
      |Q.coeff d| ≤ (B:ℝ)/(B:ℝ)^H ∧
      (|P.coeff d| ≤ 2/(B:ℝ)^2 → Q.coeff d = P.coeff d) := by
  let Q := lagPoly s slot f
  have hq : Q.natDegree ≤ d := (degree_lagPoly _ _ _).trans (by omega)
  have hval : ∀ i ∈ s, Q.eval (slot i) = f i := eval_lagPoly s slot f slot_injective
  have hkB := base_ge hb hB
  have hsmall := top_small (B := B) (H := H) (by omega) s Q (by omega) (by omega) (by
    intro i hi j hj
    rw [hval i hi, hval j hj]
    exact hr i hi j hj)
  have he := exact_top hk hb hB hH s (by omega) P Q (by omega) (by omega)
    (fun i hi => (hval i hi).trans (hf i hi)) hsmall
  rw [show s.card-1 = d by omega] at he hsmall
  exact ⟨Q, hq, hval, hsmall.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast hkB) (by positivity)), he⟩

end Lift

open Lift in
/-- A narrow common bin forces real interpolation on all repeated slots.
A sufficiently small leading coefficient survives the lift unchanged. -/
theorem lift_coordinate {k b B H d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (hdb : d ≤ b)
    (hB : k^(100*b^2) ≤ B) (hH : 2 ≤ H)
    (J : Finset (Fin k)) (hJ : d < J.card)
    (f : Fin k → ℝ) (P : ℝ[X]) (hp : P.natDegree ≤ d)
    (hf : ∀ i ∈ J, f i = Int.fract (P.eval (i.val:ℝ)))
    (hr : ∀ i ∈ J, ∀ j ∈ J, ⌊(B:ℝ)^H*f i⌋ = ⌊(B:ℝ)^H*f j⌋) :
    ∃ Q : ℝ[X], Q.natDegree ≤ d ∧ (∀ i ∈ J, Q.eval (i.val:ℝ) = f i) ∧
      |Q.coeff d| ≤ (B:ℝ)/(B:ℝ)^H ∧
      (|P.coeff d| ≤ 2/(B:ℝ)^2 → Q.coeff d = P.coeff d) := by
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (show d+1 ≤ J.card by omega)
  obtain ⟨Q,hq,hv,ha,he⟩ := fit_nodes hk (hd.trans hdb) hB hH s hc hd (by omega) f P hp
    (fun i hi => hf i (hs hi)) (fun i hi j hj => hr i (hs hi) j (hs hj))
  refine ⟨Q,hq,?_,ha,he⟩
  intro i hi
  by_cases his : i ∈ s
  · exact hv i his
  have hs' : insert i s ⊆ J := insert_subset hi hs
  obtain ⟨R,hrd,hrv,_,hre⟩ := fit_nodes (d := d+1) hk (hd.trans hdb) hB hH
    (insert i s) (by rw [card_insert_of_notMem his, hc]) (by omega) (by omega)
    f P (by omega) (fun j hj => hf j (hs' hj))
    (fun j hj l hl => hr j (hs' hj) l (hs' hl))
  rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < d+1 by omega)] at hre
  have hr0 := hre (by rw [abs_zero]; positivity)
  have hr1 := natDegree_le_pred hrd hr0
  have heq : Q = R := by
    rw [← sub_eq_zero]
    apply zero_of_eval_nodes s slot slot_injective
    · exact (natDegree_sub_le _ _).trans_lt (by omega)
    · intro j hj
      rw [eval_sub, hv j hj, hrv j (mem_insert_of_mem hj), sub_self]
  rw [heq]
  exact hrv i (mem_insert_self _ _)

end Scales.Convolution
