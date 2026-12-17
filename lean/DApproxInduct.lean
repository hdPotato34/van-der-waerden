import DApproxChoose
import DApproxWidth
import DApproxZero

/-! Ordinary progression partitions from a single spectral box per step.
The entire conditional argument uses Order.Spectral only here. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

variable {C : ℕ} {R B M H : ℝ}

namespace Game

theorem approximate [Fact p.Prime] [Fintype A] [NeZero N] (hs : Spectral C)
    (s : Scale C n R B M H) (hN : N ≤ p) (hR : (p:ℝ) ≤ R*N)
    (hc : log (Fintype.card A) ≤ R) (hp : 4*M*H^(n+1) ≤ log p)
    (G : Game p n A Y) (u : Utility Y) :
    G.Result u N (log p/H^(n+1)) (1/R) := by
  induction n generalizing p N A R u with
  | zero => exact G.zero u (s.base_case hR hp) (one_div_nonneg.mpr s.ratio_pos.le)
  | succ n ih =>
    by_contra h
    obtain ⟨O,ho,ho',he,ha⟩ := threshold G u N s.ratio (s.base_case hR hp) h
    obtain ⟨o,v,W,hW,hv,hvp,hl,hw⟩ := G.choose_box u hs s hc hp ho ho' he
    obtain ⟨hwide,hW'⟩ := s.wide_box ((s.height hp).trans hl)
    obtain ⟨V,hV,hVW,hWV,⟨D⟩⟩ := root_cover s.ratio hR hv hvp hW'
    have hcard := log_alphabet n s.base s.ratio
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.base_one (Nat.le_succ (n+1)))
        s.ratio_pos.le).trans s.size_ge) hc
    have lower := G.frozen_lower_box u D o hw hV (by omega) hN hR s.ratio ho' s.size_one
      s.tol_pos s.tol_small hcard hwide s.margin
    obtain ⟨q,hq,hq₁,hq₂⟩ := PrimePartition.prime_between (Nat.mul_pos (Nat.succ_pos n) (NeZero.pos W))
    let : Fact q.Prime := ⟨hq⟩
    let : Nonempty A := ⟨G.P.phi (origin _) 0⟩
    have hqq : (n+1)*W ≤ q := by change n.succ*W ≤ q; omega
    have hWq : W ≤ q := by rw [Nat.add_mul,one_mul] at hqq; omega
    have hq₃ : log p / H ≤ log q := hl.trans
      (log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (Nat.cast_le.mpr hWq))
    obtain ⟨hnext,hbound⟩ := s.next_height hp hq₃
    have childResult (k : Fin D.N) (z t : ZMod p) :
        (G.child o v W q (D.start k) z t).Result (u.sub (D.start k) v)
          (D.len k) (log q / H^(n+1)) (1/(R*B)) := by
      have : NeZero (D.len k) := ⟨(hV.trans_le (D.lo k)).ne'⟩
      exact ih s.next ((D.hi k).le.trans (hVW.trans hWq))
        (s.next_ratio hq₂ hWV (D.lo k)) (log_letter s.base s.ratio hc) hnext _ _
    obtain ⟨a,hpart,hupper⟩ := G.frozen_upper u D o hv hV hVW hqq (s.next_error hq₂) childResult
    exact G.no_better u D o lower (ha a (hpart.mono hbound)) hupper

#print axioms approximate
end Game
end Scales.Double.Approx
