import DOrderStep

/-! Iterate the order step. L bounds ordinary progression sums of the
root weight. The width exponent at every step is bounded by H. -/
noncomputable section
namespace Scales.Double.Order
open Scales.Upper Scales.Upper.CubeDefs Real Finset
open scoped BigOperators Classical

variable {p n C : ℕ} {A : Type} [Fintype A] {B M R H L : ℝ}
local notation "F" => ZMod p

lemma size_step (hH : 100 ≤ H) (hM : 100 ≤ M) (hL : 1 ≤ L)
    {x : ℝ} (hx : H^(2*(n+1))*(4*M+log L) ≤ x) :
    4*M*H ≤ x ∧ H^(2*n)*(4*M+log (2*L)) ≤ x/H := by
  have hH1 : 1 ≤ H := by linarith
  have hL0 := log_nonneg hL
  have hH0 : 0 < H := by linarith
  constructor
  · apply le_trans _ hx
    rw [mul_comm]
    exact mul_le_mul (le_self_pow₀ hH1 (by positivity)) (by linarith)
      (by linarith) (by positivity)
  · rw [le_div_iff₀ hH0]
    apply le_trans _ hx
    rw [Nat.mul_add,Nat.mul_one,pow_add,log_mul (by norm_num) (by linarith)]
    have hh : 4*M + (log 2 + log L) ≤ H * (4*M+log L) := by
      nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ H^(2*n) * (H*(4*M + log L)) * H := by gcongr
      _ = _ := by ring

lemma score_tiny [Fact p.Prime] (hs : Spectral C)
    (P : Table p n A) {w : F → ℝ} (hw : ∀ x, |w x| ≤ 1)
    (hcap : Capped w L) (hB : 100 ≤ B) (hA : overhead n ≤ B)
    (hR : 1 ≤ R) (hM : R * B^(n+1) ≤ M) (hc : log (Fintype.card A) ≤ R)
    (hH : cost C n M ≤ H) (hL : 1 ≤ L)
    (hp : H^(2*n)*(4*M+log L) ≤ log p) :
    P.score w < 1/R := by
  have hB1 : 1 ≤ B := by linarith
  have hR0 : 0 < R := by linarith
  have hM' : R*B ≤ M :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hB1 (by positivity : n+1 ≠ 0)) hR0.le).trans hM
  have hM0 : 100 ≤ M := hB.trans ((le_mul_of_one_le_left (by linarith) hR).trans hM')
  have hH0 := hM0.trans ((cost_lb C n (by linarith : 1 ≤ M)).trans hH)
  induction n generalizing p A w R L with
  | zero =>
    apply lt_of_le_of_lt (score_zero hcap P)
    have hh : log (L*R) < log p := by
      simp only [mul_zero,pow_zero,one_mul] at hp
      rw [log_mul (by linarith) (by linarith)]
      linarith [log_le_sub_one_of_pos hR0, le_mul_of_one_le_right hR0.le hB1]
    have hpp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    rw [div_lt_div_iff₀ hpp hR0,one_mul]
    exact (log_lt_log_iff (mul_pos (by linarith) hR0) hpp).mp hh
  | succ n ih =>
    have hA' := (overhead_mono (Nat.le_succ n)).trans hA
    have hH' := (cost_mono C (by linarith : 1 ≤ M) (Nat.le_succ n)).trans hH
    obtain ⟨hp',hp''⟩ := size_step hH0 hM0 hL hp
    by_contra! hP
    obtain ⟨q,hq,Q,u,hu,hc',hs',hq'⟩ := step hs P hw hcap hB hA' hR hM hc hH' hp' hP
    have hR' := one_le_mul_of_one_le_of_one_le hR hB1
    have hM'' : R*B*B^(n+1) ≤ M := by
      rw [mul_assoc,← pow_succ']
      exact hM
    let : Nonempty A := ⟨P.phi (origin _) 0⟩
    exact (not_lt.mpr hs') (ih Q hu hc' hA' hR' hM'' (log_letter hB hR hc)
      hH' (by linarith) (hp''.trans hq') (by linarith)
      ((mul_le_mul_of_nonneg_left (le_self_pow₀ hB1 (by positivity : n+1 ≠ 0))
        (by linarith : 0 ≤ R*B)).trans hM''))

#print axioms score_tiny
end Scales.Double.Order
