import LRCycle
import LNPrime

/-! A common lower bound for prime cycles and ordinary intervals. -/
namespace Scales.Convolution.Num
open Real

def AllRadixCoded : Prop :=
  ∀ u t k p, 2 ≤ k → 65536 ≤ u → t ≤ 2*u^4 → CodedRadix u t k p

theorem in_band_of_coded {u k r : ℕ} (hk : 2 ≤ k) (hu : 65536 ≤ u) (hr : 2 ≤ r)
    (hb : band u k r) (hc : AllRadixCoded) :
    ∃ p : ℕ, Nat.Prime p ∧ k < p ∧
      log 2 * ((depth u k:ℝ)+1) * (6*(u:ℝ)^8 - (depth u k:ℝ)^2/2 - 2*(u:ℝ)^7) ≤
        log (log (p:ℝ)) ∧
      ∃ χ : ℕ → Fin r, PeriodicAvoids p k r χ ∧ Avoids p k r (fun x => χ x.val) := by
  obtain ⟨ht,htk⟩ := depth_bounds u hk
  obtain ⟨p,hp,hbig,hl,hsize⟩ := prime hu ht
  have hkp : k < p := (hb.upper hr).trans_lt
    ((K_mono (show u+1 ≤ u+3 by omega)).trans_lt hbig)
  obtain ⟨χ,hχ⟩ := cycle_of_coded hu hk hr hb ht htk hp hkp.le hsize (hc _ _ _ _ hk hu ht)
  exact ⟨p,hp,hkp,growth hu ht hl,χ,hχ,restriction hk hχ⟩

theorem uniform_of_coded {k r : ℕ} (hk : 2 ≤ k) (hlarge : K 65536 ≤ k) (hr : 2 ≤ r)
    (hc : AllRadixCoded) :
    ∃ u p : ℕ, 65536 ≤ u ∧ band u k r ∧ Nat.Prime p ∧ k < p ∧
      log 2 * ((depth u k:ℝ)+1) * (6*(u:ℝ)^8 - (depth u k:ℝ)^2/2 - 2*(u:ℝ)^7) ≤
        log (log (p:ℝ)) ∧
      ∃ χ : ℕ → Fin r, PeriodicAvoids p k r χ ∧ Avoids p k r (fun x => χ x.val) := by
  obtain ⟨u,hu,hb⟩ := band_exists hlarge hr
  obtain ⟨p,h⟩ := in_band_of_coded hk hu hr hb hc
  exact ⟨u,p,hu,hb,h⟩

#print axioms uniform_of_coded
end Scales.Convolution.Num
