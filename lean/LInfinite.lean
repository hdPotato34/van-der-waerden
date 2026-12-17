import LCStair
import LIUniform
import LFiniteSign
import LSBands
import LESpec

/-! One signing of all integers, with uniform cancellation for every
start and for all steps in a growing range. -/
noncomputable section
namespace Scales.Convolution.Num
open Real
open scoped Classical

def modulus (u : ℕ) : ℕ :=
  if hu : 65536 ≤ u then (prime hu (le_refl (2*u^4))).choose else 0

def signal (u : ℕ) (a : ℤ) := label u (2*u^4) (modulus u) (sample u (modulus u) a)

theorem signal_init (u : ℕ) (hu : u < 65536) (a b : ℤ) : signal u a = signal u b := by
  simp [signal,sample,lambda,modulus,hu.not_ge]

theorem signal_grid (u : ℕ) (a b : ℤ)
    (he : a / (A u:ℤ) = b / (A u:ℤ)) : signal u a = signal u b := by
  simp only [signal,sample,he]

theorem signal_codes : BandCodes signal :=
  fun j _ _ hk => staircase_coded j (modulus j) hk

theorem signal_repeats (u : ℕ) (hu : 65536 ≤ u) (a : ℤ) (d : ℕ)
    (hd : InBand u d) :
    Repeats (2^(2*u^4)) (fun i : Fin (K (u+3)) =>
      signal u (a+(i.val:ℤ)*(d:ℤ))) := by
  have ⟨hp,_,hl,hs⟩ := (prime hu (le_refl (2*u^4))).choose_spec
  unfold signal modulus
  rw [dite_eq_left hu]
  exact step_mult hu hp hl hs a d hd

theorem signed_grids : ∃ f : ℤ → Bool, BandSigned signal InBand f :=
  signed_bands signal InBand signal_codes signal_init signal_repeats

theorem infinite_of_grids {f : ℤ → Bool} (hf : BandSigned signal InBand f) :
    InfiniteGood f := by
  intro c hc ε he
  obtain ⟨v,hv,hε⟩ := small_fraction he
  obtain ⟨m,hm⟩ := A_cover hc v
  refine ⟨max m (A v*K (v+3)),fun k hk a d hd hd' => ?_⟩
  obtain ⟨u,hvu,_,huk,_,hu⟩ := hm k ((le_max_left _ _).trans hk)
  have hdu : d < A (u+1) := by exact_mod_cast hd'.trans_lt hu
  exact (uniform_discrepancy signal_grid hf hv hvu ((le_max_right _ _).trans hk)
    huk a d hd hdu).trans (mul_le_mul_of_nonneg_right (hε v le_rfl) (Nat.cast_nonneg _))

theorem one_signing : ∃ f : ℤ → Bool, InfiniteGood f := by
  obtain ⟨f,h⟩ := signed_grids
  exact ⟨f,infinite_of_grids h⟩

#print axioms signed_grids
#print axioms one_signing
end Scales.Convolution.Num
