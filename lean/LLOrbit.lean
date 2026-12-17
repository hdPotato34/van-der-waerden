import LLOrbitBase
import LLMultiplicity
import LHDetect
import LLabel
import CyclicPrime

/-! The radix orbit on a cyclic group and the repeated-label bound. -/
noncomputable section
namespace Scales.Convolution
open Hankel

theorem multiplicity : Multiplicity :=
  multiplicity_of_detect Hankel.detect Hankel.support

def radixLabel (n N b B H t T p : ℕ) [NeZero N] (a : ℤ) :=
  fullLabel B H t (treeKernel n N b B T) (radixPoint n N b (B^((b^n)^t)) p a)

variable {k n N b B H t T p : ℕ} [NeZero N]

theorem radixLabel_mod_nat (n N b B H t T : ℕ) [NeZero N] (hp : 0 < p) (a : ℕ) :
    radixLabel n N b B H t T p (a%p : ℕ) = radixLabel n N b B H t T p a := by
  rw [radixLabel, radixLabel, radix_mod_nat n N b _ hp]

theorem radix_linear
    (hk : 2 ≤ k) (hn : 0 < n) (hb : 2 ≤ b) (hd : 2^t ≤ b)
    (hN : 5^t*b ≤ N) (hH : 100*n*(5^t*b)+2 ≤ H)
    (hB : k^(100*b^2) ≤ B) (hK : (2*n*(5^t*b)^n+2)^8 ≤ B)
    (hT : (b^n)^t ≤ 2^T) (hD : 5^t*b ≤ 2^T)
    (hp : 0 < p) (hsize : p ≤ (B^((b^n)^t))^(b^n))
    (u : Fin k → ℤ) (J : Finset (Fin k))
    (ha : ∃ a c : ℝ, ∀ j ∈ J, (u j:ℝ) = a+c*(j.val:ℝ))
    (hs : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → u j%p ≠ u l%p)
    (hr : ∀ j ∈ J, ∀ l ∈ J, radixLabel n N b B H t T p (u j) =
      radixLabel n N b B H t T p (u l)) :
    J.card ≤ 2^t := by
  let Q := B^((b^n)^t)
  have hbN : b ≤ N := (show b ≤ 5^t*b by simpa using Lift.width_mono b (Nat.zero_le t)).trans hN
  have hQ : 2 ≤ Q := (hk.trans (Lift.base_ge (by omega : 1 ≤ b) hB)).trans
    (Nat.le_self_pow (by positivity : (b^n)^t ≠ 0) _)
  let y := fun j => radixPoint n N b Q p (u j)
  refine multiplicity hk hn hb hd hN hH hB hK hT hD y J (fun j _ i hi => radix_support _ _ hi)
    ?_ ?_ (fun w hw j hj l hl => fullLabel_eq (hr j hj l hl) w hw)
  · obtain ⟨a,c,hac⟩ := ha
    refine ⟨fun i => radixFreq b Q p i * a, fun i => radixFreq b Q p i * c, ?_⟩
    intro j hj i
    unfold y radixPoint
    rw [hac j hj, mul_add, mul_assoc]
  · intro j hj l hl hjl
    obtain ⟨i,hi⟩ := radix_separation hbN hQ hp hsize (hs j hj l hl hjl)
    refine ⟨i,?_⟩
    simpa only [y,Q,Nat.cast_pow] using hi

theorem radix_ordinary
    (hk : 2 ≤ k) (hn : 0 < n) (hb : 2 ≤ b) (hd : 2^t ≤ b)
    (hN : 5^t*b ≤ N) (hH : 100*n*(5^t*b)+2 ≤ H)
    (hB : k^(100*b^2) ≤ B) (hK : (2*n*(5^t*b)^n+2)^8 ≤ B)
    (hT : (b^n)^t ≤ 2^T) (hD : 5^t*b ≤ 2^T)
    (hp : Nat.Prime p) (hkp : k ≤ p) (hsize : p ≤ (B^((b^n)^t))^(b^n))
    (a d : ℕ) (hd0 : 0 < d) (hdp : d < p)
    (J : Finset (Fin k))
    (hr : ∀ j ∈ J, ∀ l ∈ J, radixLabel n N b B H t T p (a+j.val*d : ℕ) =
      radixLabel n N b B H t T p (a+l.val*d : ℕ)) :
    J.card ≤ 2^t := by
  refine radix_linear hk hn hb hd hN hH hB hK hT hD hp.pos hsize
    (fun j => (a+j.val*d : ℕ)) J ?_ ?_ hr
  · refine ⟨a,d,?_⟩
    intro j _
    simp [mul_comm]
  · intro j _ l _ hjl
    rw [← Int.natCast_emod, ← Int.natCast_emod]
    have h : (a+j.val*d)%p ≠ (a+l.val*d)%p := by
      rcases lt_or_gt_of_ne hjl with e | e
      · exact Scales.cyclic_indices hp hkp a d hd0 hdp j l e
      · exact (Scales.cyclic_indices hp hkp a d hd0 hdp l j e).symm
    exact_mod_cast h

end Scales.Convolution
