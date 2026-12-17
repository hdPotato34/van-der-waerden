import LRWidth
import LRInterval

/-! Relative asymptotic lower bound for every number of colours at once. -/
namespace Scales.Convolution.Num
open Real

theorem quantitative_of_coded {j k r : ℕ} (hj : 65536 ≤ j) (hlarge : K j ≤ k)
    (hr : 2 ≤ r) (hc : AllRadixCoded) :
    ∃ p : ℕ, Nat.Prime p ∧ k < p ∧
      (1-36/(j:ℝ))*optDepth k r*(logArea k r - optDepth k r ^ 2 / 2) ≤
        log (log (p:ℝ)) / log 2 ∧
      ∃ χ : ℕ → Fin r, PeriodicAvoids p k r χ ∧ Avoids p k r (fun x => χ x.val) := by
  have hk : 2 ≤ k := (show 2 ≤ K j by exact Nat.le_self_pow (by positivity) _).trans hlarge
  obtain ⟨u,hju,hb⟩ := band_exists hlarge hr
  obtain ⟨p,hp,hkp,hl,hχ⟩ := in_band_of_coded hk (hj.trans hju) hr hb hc
  refine ⟨p,hp,hkp,(le_div_iff₀ log_two_pos).mpr ?_,hχ⟩
  refine le_trans (le_of_eq ?_) ((uniform_factor hj hju hlarge hk hr hb).trans hl)
  ring

theorem asymptotic_of_coded (hc : AllRadixCoded) (ε : ℝ) (he : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k r : ℕ, k₀ ≤ k → 2 ≤ r →
      ∃ p : ℕ, Nat.Prime p ∧ k < p ∧
        (1-ε)*optDepth k r*(logArea k r - optDepth k r ^ 2 / 2) ≤
          log (log (p:ℝ)) / log 2 ∧
        ∃ χ : ℕ → Fin r, PeriodicAvoids p k r χ ∧ Avoids p k r (fun x => χ x.val) := by
  obtain ⟨i,hi⟩ := exists_nat_gt (36/ε)
  let j := max 65536 i
  have hj : 65536 ≤ j := le_max_left _ _
  have hj' : 36/ε ≤ (j:ℝ) := hi.le.trans (by exact_mod_cast (le_max_right 65536 i))
  have he' : 36/(j:ℝ) ≤ ε := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < j), mul_comm]
    exact (div_le_iff₀ he).mp hj'
  refine ⟨K j, ?_⟩
  intro k r hlarge hr
  obtain ⟨p,hp,hkp,hl,hχ⟩ := quantitative_of_coded hj hlarge hr hc
  refine ⟨p,hp,hkp,le_trans ?_ hl,hχ⟩
  have hk : 2 ≤ k := (show 2 ≤ K j by exact Nat.le_self_pow (by positivity) _).trans hlarge
  obtain ⟨u,hju,hb⟩ := band_exists hlarge hr
  have hs : 0 ≤ optDepth k r := le_min (sqrt_nonneg _)
    (div_nonneg (log_natCast_nonneg _) log_two_pos.le)
  have hw : 0 ≤ logArea k r - optDepth k r ^ 2 / 2 := by
    linarith only [(depth_square_error (hj.trans hju) hk hr hb).2,sq_nonneg (optDepth k r)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_left he' 1) hs) hw

#print axioms quantitative_of_coded
#print axioms asymptotic_of_coded
end Scales.Convolution.Num
