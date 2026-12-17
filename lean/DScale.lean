import DCapIncrement
import UpperBudget

/-! Parameters for the grid and for iterating through its orders.
All exponents are explicit polynomials in the progression length once
the absolute coefficient in the spectral theorem has been fixed. -/
noncomputable section
namespace Scales.Double.Density
open Scales.Upper Scales.Upper.Completion Scales.Upper.CountGap
open Scales.Upper.IntervalStep Scales.Double.Order Real Finset
open scoped BigOperators Classical

open UpperBudget (rounds rounds_size rounds_suffice log_r log_precision Forces)

def bins (k r : ℕ) := 2^19*k^3*r^k
def alphaSize (k m : ℕ) := (m:ℝ)^(12*k+4)
def upperSize (k m : ℕ) := alphaSize k m ^ (k+2)
def loss (C k m : ℕ) := cost C k (upperSize k m)
def D (C k r : ℕ) := loss C k (bins k r) ^ (2*k+2)

variable {k m r p : ℕ} {C : ℕ}

lemma bins_eq (hk : 3 ≤ k) (hr : 2 ≤ r) :
    (bins k r:ℝ) = 8*(2 / error k r) := by
  simp only [bins,error,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow]
  field_simp
  ring

lemma bins_size (hk : 3 ≤ k) (hr : 2 ≤ r) :
    (100:ℝ) ≤ bins k r ∧ 4*((k:ℝ)+1) ≤ bins k r ∧
    16/(bins k r:ℝ) ≤ error k r ∧ 16*k*(r:ℝ)^k ≤ bins k r := by
  obtain ⟨he,he',hh⟩ := PrimePartition.error_bounds k r hk (by exact_mod_cast hr)
  have h1 : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hu : (1:ℝ) ≤ (r:ℝ)^k := one_le_pow₀ (by exact_mod_cast (show 1 ≤ r by omega))
  have hv := (le_mul_of_one_le_right (by positivity) hu).trans hh
  rw [bins_eq hk hr]
  refine ⟨by linarith,by linarith,?_,by linarith⟩
  exact le_of_eq (by field_simp;ring)

lemma grid_size (hk : 3 ≤ k) (hm : 100 ≤ (m:ℝ)) (hkm : 4*((k:ℝ)+1) ≤ m) :
    (k:ℝ)*(1/((↑(m^4:ℕ)):ℝ)) ≤ 1/(m:ℝ)^2 ∧
    (k:ℝ)*log (((m^4:ℕ):ℝ)+1) < (↑(m^12:ℕ):ℝ)*(1/(m:ℝ)^2)^2 ∧
    log (Fintype.card (Grid.Cell k (m^12) → Fin (m^4+1))) ≤ alphaSize k m ∧
    overhead k ≤ alphaSize k m := by
  have hpos : 0 < (m:ℝ) := by linarith
  have hm1 : 1 ≤ (m:ℝ) := by linarith
  have hk' : (k:ℝ) < m := by linarith
  have hw : (k:ℝ) ≤ (m:ℝ)^2 := by nlinarith
  have hl : log ((m:ℝ)^4+1) ≤ (m:ℝ)^4 := by
    linarith [log_le_sub_one_of_pos (show 0 < (m:ℝ)^4+1 by positivity)]
  refine ⟨?_,?_,?_,?_⟩
  · rw [Nat.cast_pow]
    field_simp
    linarith
  · rw [Nat.cast_pow,Nat.cast_pow]
    calc
      _ ≤ k * (m:ℝ)^4 := mul_le_mul_of_nonneg_left hl (by positivity)
      _ < (m:ℝ)^4*(m:ℝ)^4 :=
        mul_lt_mul_of_pos_right (hk'.trans_le (le_self_pow₀ hm1 (by norm_num))) (by positivity)
      _ = _ := by field_simp
  · simp only [Grid.Cell,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
      Nat.cast_add,Nat.cast_one,log_pow]
    rw [alphaSize,pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  · unfold overhead alphaSize
    calc
      _ ≤ (m:ℝ)*((m:ℝ)^(k+1)) :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hkm _) (by positivity) (by positivity)
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ hm1 (by omega)

lemma cascade (k C : ℕ) (hm : 100 ≤ (m:ℝ)) :
    (m:ℝ) ≤ alphaSize k m ∧ alphaSize k m ≤ upperSize k m ∧
    upperSize k m ≤ loss C k m ∧ loss C k m ≤ loss C k m ^ (2*k+2) := by
  have ha : (m:ℝ) ≤ alphaSize k m := le_self_pow₀ (by linarith) (by positivity)
  have hb : alphaSize k m ≤ upperSize k m := le_self_pow₀ (by linarith) (by positivity)
  have hc : upperSize k m ≤ loss C k m := cost_lb C k (by linarith)
  exact ⟨ha,hb,hc,le_self_pow₀ (by linarith) (by positivity)⟩

#print axioms grid_size
lemma width_budget (k : ℕ) {H M x : ℝ} (hH : 100 ≤ H) (hM : M ≤ H)
    (hx : (H^(2*k+2))^2 ≤ x) :
    H^(2*k)*(4*M+log (exp (x/H^(2*k+2)))) ≤ x := by
  have h0 : 0 < H := by linarith
  have h1 : 1 ≤ H := by linarith
  have hpow : H ≤ H^(2*k+2) := le_self_pow₀ h1 (by positivity)
  have x0 : 0 ≤ x := (sq_nonneg _).trans hx
  have hden : 0 < H^(2*k+2) := by positivity
  have hw : H^(2*k)*2 ≤ H^(2*k+2) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hu : 4*M ≤ x/H^(2*k+2) := by
    rw [le_div_iff₀ hden]
    have hhu : H^2 ≤ H^(2*k+2) := pow_le_pow_right₀ h1 (by omega)
    exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith : 4*M ≤ H^(2*k+2)) hden.le)
      (by nlinarith)
  rw [log_exp]
  calc
    _ ≤ H^(2*k)*(2*(x/H^(2*k+2))) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ H^(2*k+2)*(x/H^(2*k+2)) := by rw [← mul_assoc]; gcongr
    _ = _ := by field_simp

theorem D_large (C : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r) :
    100 ≤ D C k r ∧ 16*k*(r:ℝ)^k ≤ D C k r := by
  obtain ⟨hm,_,_,hu⟩ := bins_size hk hr
  obtain ⟨ha,hb,hc,hd⟩ := cascade k C hm
  exact ⟨hm.trans (ha.trans (hb.trans (hc.trans hd))),hu.trans (ha.trans (hb.trans (hc.trans hd)))⟩

theorem signed_input [Fact p.Prime] (hs : Spectral C) (hk : 3 ≤ k) (hr : 2 ≤ r)
    {x : ℝ} (hx : (D C k r)^2 ≤ x) (hp : x ≤ log p) :
    SignedTest p k (exp (x / D C k r)) (error k r) := by
  intro hkp A I c hA hI hc hc' hcap
  obtain ⟨hm,hkm,hξ,_⟩ := bins_size hk hr
  obtain ⟨ha,hb,hu,_⟩ := cascade k C hm
  obtain ⟨hqz,hq,hlog,hA'⟩ := grid_size hk hm hkm
  have hmp : 0 < bins k r := by exact_mod_cast (show (0:ℝ)<bins k r by linarith)
  have hx0 : 0 ≤ x := (sq_nonneg _).trans hx
  have hD : 0 < D C k r := lt_of_lt_of_le (by norm_num) (D_large C hk hr).1
  apply approximate hs (by omega) hkp hmp hξ (by positivity : 0 < bins k r ^12)
    (by positivity : 0 < bins k r ^4) hqz hq (hm.trans ha) hA' ha (le_refl _)
    hlog (le_refl _) (one_le_exp_iff.mpr (div_nonneg hx0 hD.le)) _ hA hI hc hc' hcap
  exact (width_budget k (hm.trans (ha.trans (hb.trans hu))) hu hx).trans hp

theorem step (hs : Spectral C) (hk : 3 ≤ k) (hr : 2 ≤ r) (n : ℕ)
    (hn : (D C k r)^2 ≤ log n)
    (A : Finset ℕ) (hA : A ⊆ range n)
    (hf : ∀ x d : ℕ, 0 < d → (∀ j : Fin k, x+j.val*d ∈ A) → False)
    (hd : 1/(r:ℝ) ≤ (A.card:ℝ)/n) :
    ∃ S : Finset ℕ, S ⊆ range n ∧ Ordinary S ∧
      exp (log n / D C k r) ≤ (S.card:ℝ) ∧
      gain k * ((A.card:ℝ)/n)*S.card < ((S ∩ A).card:ℝ) := by
  obtain ⟨hd1,hdr⟩ := D_large C hk hr
  have h2 : D C k r ≤ log n := by nlinarith
  have hn' : 0 < n := by
    by_contra! hx
    have hz : n = 0 := by omega
    rw [hz,Nat.cast_zero,log_zero] at h2
    linarith
  have hnp : (0:ℝ) < n := by positivity
  have hreq := hdr.trans (h2.trans (log_le_self hnp.le))
  obtain ⟨p,hp,hlo,hhi⟩ := PrimePartition.prime_between hn'
  let : Fact p.Prime := ⟨hp⟩
  exact interval_increment hk hlo hhi hA hf (by exact_mod_cast hr) (exp_pos _).le hd hreq
    (signed_input hs hk hr hn (log_le_log hnp (by exact_mod_cast (show n ≤ p by omega))))

#print axioms step

end Scales.Double.Density
