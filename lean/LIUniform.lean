import LIActive
import LIResidue

/-! A common estimate for all smaller steps, including step one. -/
namespace Scales.Convolution.Num
open Pieces
open scoped Classical

theorem covering_band {v u d : ℕ} (h : A v ≤ d) (hd : d < A (u+1)) :
    ∃ i, v ≤ i ∧ i ≤ u ∧ InBand i d := by
  have hp : ∃ i, d < A (i+1) := ⟨u,hd⟩
  let i := Nat.find hp
  have hi : d < A (i+1) := Nat.find_spec hp
  have hv : v ≤ i := by
    by_contra! hc
    exact hi.not_ge ((A_mono hc).trans h)
  refine ⟨i,hv,Nat.find_min' hp hd,?_,hi⟩
  rcases Nat.eq_zero_or_pos i with hz|hi'
  · exact (A_mono (show i ≤ v by omega)).trans h
  · have hh : i - 1 < Nat.find hp := by change i-1 < i; omega
    have hn := Nat.find_min hp hh
    rw [Nat.sub_add_cancel hi'] at hn
    exact le_of_not_gt hn

theorem step_multiple {v d : ℕ} (hv : 65536 ≤ v) (hd : 1 ≤ d) (hd' : d < A v) :
    ∃ h, 0 < h ∧ h ≤ A v ∧ InBand v (h*d) := by
  have hv' : 65536 < v := by
    by_contra! hc
    rw [show v = 65536 by omega,A_start] at hd'
    omega
  have hgap : 2*A v < A (v+1) := by
    have h := A_double (show 65536 ≤ v-1 by omega)
    rwa [show v-1+1=v by omega,show v-1+2=v+1 by omega] at h
  have hh := Nat.le_mul_of_pos_right (A v) hd
  have hp : ∃ h, A v ≤ h*d := ⟨A v,hh⟩
  let h := Nat.find hp
  have hl : A v ≤ h*d := Nat.find_spec hp
  have h0 : 0 < h := by
    by_contra! hc
    rw [show h = 0 by omega,zero_mul] at hl
    omega
  have h1 : (h-1)*d < A v :=
    lt_of_not_ge (Nat.find_min hp (show h-1 < h by omega))
  refine ⟨h,h0,Nat.find_min' hp hh,hl,?_⟩
  have he : (h-1)*d+d = h*d := by rw [← Nat.succ_mul,show (h-1).succ = h by omega]
  omega

theorem uniform_discrepancy {β : ℕ → Type} {W : ∀ j, ℤ → β j} {f : ℤ → Bool}
    (hw : ∀ j (x y : ℤ), x / (A j:ℤ) = y / (A j:ℤ) → W j x = W j y)
    (hf : BandSigned W InBand f)
    {v u k : ℕ} (hv : 65536 ≤ v) (_hvu : v ≤ u)
    (hvk : A v * K (v+3) ≤ k) (huk : K (u+3) ≤ k)
    (a : ℤ) (d : ℕ) (hd : 1 ≤ d) (hd' : d < A (u+1)) :
    |Balance.score (fun i : Fin k => a + (i.val:ℤ)*(d:ℤ)) f| ≤ 6/(2:ℝ)^v * k := by
  by_cases h : A v ≤ d
  · obtain ⟨i,hvi,hiu,hband⟩ := covering_band h hd'
    have hk := (K_mono (Nat.add_le_add_right hiu 3)).trans huk
    refine (active_discrepancy hw hf (hv.trans hvi) a d hband k hk).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (pow_le_pow_right₀ (by norm_num) hvi)) (by positivity)
  · obtain ⟨m,hm,hma,hma'⟩ := step_multiple hv hd (lt_of_not_ge h)
    rw [score_eq]
    refine residue_bound hm ((Nat.mul_le_mul_right _ hma).trans hvk) ?_ a
    intro x q hq
    rw [← score_eq]
    exact active_discrepancy hw hf hv x (m*d) hma' q hq

#print axioms uniform_discrepancy
end Scales.Convolution.Num
