import DOrderCap
import PrimePartition

/-! One step of order reduction preserving a signed lower bound,
with all losses uniform in the initial prime. -/
noncomputable section
namespace Scales.Double.Order
open Scales.Upper Scales.Upper.CubeDefs Real Finset
open scoped BigOperators Classical

variable {p n C : ℕ} {A : Type} [Fintype A] {B M R H L : ℝ}
local notation "F" => ZMod p

def overhead (n : ℕ) := 2 * (4 * ((n:ℝ)+1))^(n+1)

lemma overhead_mono : Monotone overhead := by
  intro i j h
  unfold overhead
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (pow_le_pow_left₀ (by positivity) (show 4*((i:ℝ)+1) ≤ 4*((j:ℝ)+1) by gcongr) _).trans ?_
  exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (Nat.succ_le_succ h)

lemma log_letter [Nonempty A] (hB : 100 ≤ B) (hR : 1 ≤ R)
    (hc : log (Fintype.card A) ≤ R) :
    log (Fintype.card (Letter A)) ≤ R*B := by
  have ha : (Fintype.card A:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Letter,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  rw [log_mul ha (by positivity),log_mul ha (by positivity),log_mul ha (by norm_num)]
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma log_alphabet (n : ℕ) (hB : 100 ≤ B) (hR : 1 ≤ R)
    (hM : R * B^(n+1) ≤ M) (hc : log (Fintype.card A) ≤ R) :
    log (Fintype.card (Vertex n → A)) ≤ M := by
  simp only [Vertex, Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,log_pow]
  rw [mul_comm]
  apply le_trans _ hM
  rw [Nat.cast_ofNat]
  have h1 : (2:ℝ)^n ≤ B^(n+1) :=
    (pow_le_pow_left₀ (by norm_num) (by linarith : 2 ≤ B) n).trans
    (pow_le_pow_right₀ (by linarith) (Nat.le_succ n))
  exact mul_le_mul hc h1 (by positivity) (by linarith)

lemma cost_mono (C : ℕ) (hM : 1 ≤ M) : Monotone (fun i : ℕ => cost C i M) := by
  intro i j h
  exact pow_le_pow_right₀ hM (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _)

lemma cost_lb (C n : ℕ) (hM : 1 ≤ M) : M ≤ cost C n M :=
  le_self_pow₀ hM (by positivity)

lemma pad_ratio {q W : ℕ} (hW : 0 < W) (hq : 0 < q)
    (hp : q < 4*((n+1)*W)) (ha : overhead n ≤ B) (hr : 1 ≤ R)
    {S : ℝ} (hs : 1/R ≤ S + 5*(1/(16*R))) :
    1/(R*B) ≤ ((W:ℝ)/q)^(n+1)*S := by
  have hR : 0 < R := by linarith
  have hW' : 0 < (W:ℝ) := by positivity
  have hq' : 0 < (q:ℝ) := by positivity
  have hS : 1/(2*R) ≤ S := by
    have hx : 1/(2*R) + 5*(1/(16*R)) ≤ 1/R := by field_simp; norm_num
    linarith
  have hs' : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hq1 : (q:ℝ) < 4*(((n:ℝ)+1)*W) := by exact_mod_cast hp
  have ht : 1 / (4*((n:ℝ)+1)) ≤ W/(q:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hq']
    linarith
  have hh := mul_le_mul (pow_le_pow_left₀ (by positivity) ht (n+1)) hS
    (by positivity) (by positivity)
  apply le_trans _ hh
  have hb : 0 < overhead n := by unfold overhead; positivity
  refine le_trans (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ha hR.le)) ?_
  unfold overhead
  rw [div_pow, one_pow]
  exact le_of_eq (by field_simp)

lemma wide (hM : 100 ≤ M) (hα : 0 < R) (hαM : 1/R ≤ M) :
    log (100 * exp M / R) ≤ 4*M := by
  rw [div_eq_mul_one_div, log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (exp_pos _).ne', log_exp]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100),
    log_le_sub_one_of_pos (by positivity : 0 < 1/R)]

lemma step [Fact p.Prime] (hs : Spectral C)
    (P : Table p (n+1) A) {w : F → ℝ} (hw : ∀ x, |w x| ≤ 1)
    (hcap : Capped w L) (hB : 100 ≤ B) (hA : overhead n ≤ B)
    (hR : 1 ≤ R) (hM : R * B^(n+2) ≤ M) (hc : log (Fintype.card A) ≤ R)
    (hH : cost C n M ≤ H) (hp : 4*M*H ≤ log p) (hP : 1/R ≤ P.score w) :
    ∃ (q : ℕ) (_ : Fact q.Prime) (Q : Table q n (Letter A)) (u : ZMod q → ℝ),
      (∀ x, |u x| ≤ 1) ∧ Capped u (2*L) ∧ 1/(R*B) ≤ Q.score u ∧ log p / H ≤ log q := by
  have hB1 : 1 ≤ B := by linarith
  have hR0 : 0 < R := by linarith
  have hM' : R*B ≤ M :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hB1 (by positivity : n+2 ≠ 0)) hR0.le).trans hM
  have hM0 : 100 ≤ M := hB.trans ((le_mul_of_one_le_left (by linarith) hR).trans hM')
  have hC := cost_lb C n (by linarith : 1 ≤ M)
  have hC0 : 0 < cost C n M := by linarith
  let α := 1/(16*R)
  have hα : 0 < α := by unfold α; positivity
  have hα' : α ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hαM : 1/α ≤ M := by
    simp [α]
    nlinarith
  have hsize : H ≤ log p := le_trans (le_mul_of_one_le_left (by linarith) (by linarith)) hp
  have hwide : log (100 * exp M / α) ≤ log p / cost C n M := by
    apply (wide hM0 hα hαM).trans
    exact (le_div_iff₀ hC0).mpr ((mul_le_mul_of_nonneg_left hH (by linarith)).trans hp)
  have hc' := log_alphabet n hB hR (le_trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (Nat.le_succ (n+1))) hR0.le) hM) hc
  obtain ⟨o,v,W,hW,z,t,hv,hvp,hlog,hacc⟩ := select_box P hs (by linarith)
    hα hα' hαM hc' hw (hH.trans hsize) hwide
  have hW0 := NeZero.pos W
  obtain ⟨q,hq,hq1,hq2⟩ := PrimePartition.prime_between (by positivity : 0 < (n+1)*W)
  let : Fact q.Prime := ⟨hq⟩
  refine ⟨q,this,pad P o v W q z t,subroot w z v W q,subroot_unit hw _ _ _ _,
    hcap.sub _ hv hvp,?_,?_⟩
  · rw [pad_score _ _ _ _ _ _ (by omega)]
    exact pad_ratio hW0 hq.pos hq2 hA hR (hP.trans hacc)
  · have hWq : W ≤ q := by rw [Nat.add_mul,one_mul] at hq1; omega
    exact (div_le_div_of_nonneg_left (by linarith : 0 ≤ log p) hC0 hH).trans
      (hlog.trans (log_le_log (by positivity) (by exact_mod_cast hWq)))

#print axioms step

end Scales.Double.Order
