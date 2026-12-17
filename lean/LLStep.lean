import LLSize
import LLSpec

/-! Applying a Hankel detector to a polynomial lift. -/
noncomputable section
namespace Scales.Convolution.Lift
open Hankel Finset

variable {n N b B H k t T s : ℕ} [NeZero N]

theorem width_mono (b : ℕ) (h : s ≤ t) : 5^s*b ≤ 5^t*b :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

theorem step_precision {D : ℕ} (hn : 0 < n) (h : 100*n*D+2 ≤ H) : 3*D+2 ≤ H :=
  (Nat.add_le_add_right (Nat.mul_le_mul_right D (show 3 ≤ 100*n by omega)) _).trans h

theorem advance (hdet : Detect) (hsupp : Support)
    (hk : 2 ≤ k) (hn : 0 < n) (hb : 2 ≤ b) (hd : 2^t ≤ b)
    (hN : 5^t*b ≤ N) (hH : 100*n*(5^t*b)+2 ≤ H)
    (hB : k^(100*b^2) ≤ B) (hK : (2*n*(5^t*b)^n+2)^8 ≤ B) (hT : (b^n)^t ≤ 2^T)
    (hD : 5^t*b ≤ 2^T)
    (hst : s < t)
    {J : Finset (Fin k)} (hJ : 2^t < J.card) {y : Fin k → Ambient n N → ℝ}
    (q : Node J y (2^s) B H)
    (hs : ∀ i, ¬ (∀ v, (i v).val < 5^s*b) → q.z i = 0)
    (hl : ∃ i, 1 ≤ |q.z i| * (B:ℝ)^(3*((b^n)^(t-s))))
    (hr : ∀ a : Edge n T, ∀ j ∈ J, ∀ l ∈ J,
      record B H (child (treeKernel n N b B T s a) (y j)) =
      record B H (child (treeKernel n N b B T s a) (y l))) :
    ∃ a : Edge n T, ∃ p : Node J (fun j => child (treeKernel n N b B T s a) (y j))
        (2^(s+1)) B H,
      (∀ i, ¬ (∀ v, (i v).val < 5^(s+1)*b) → p.z i = 0) ∧
      ∃ i, 1 ≤ |p.z i| * (B:ℝ)^(3*((b^n)^(t-(s+1)))) := by
  let D := 5^s*b
  let r := (b^n)^(t-(s+1))
  have h1 : 1 < B := hk.trans (base_ge (by omega : 1 ≤ b) hB)
  have hbD : b ≤ D := by
    simpa using width_mono b (Nat.zero_le s)
  have hDt : D ≤ 5^t*b := width_mono b hst.le
  have hDsucc : 5^(s+1)*b = 5*D := by unfold D; ring
  have hDN : 5*D ≤ N := by
    rw [← hDsucc]
    exact (width_mono b hst).trans hN
  have hDB : (2*n*D^n+2)^8 ≤ B :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hDt n)) 2) 8).trans hK
  have hDH : 100*n*D+2 ≤ H :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hDt) 2).trans hH
  have hrT : r ≤ 2^T :=
    (Nat.pow_le_pow_right (by positivity : 0 < b^n) (Nat.sub_le t (s+1))).trans hT
  have he : (b^n)^(t-s) ≤ r*D^n := by
    rw [show t-s = t-(s+1)+1 by omega, pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbD n)
  have hh := lower_mono h1 he hl
  rw [← mul_assoc] at hh
  obtain ⟨j,hj,g,hg,h,hh',x,hx⟩ := hdet hn (hb.trans hbD) hDN hDB hrT (hDt.trans hD) q.z hs
    (fun i => (q.upper h1 hDH i).le) hh
  obtain ⟨hj1,hjn⟩ := mem_Icc.mp hj
  let a : Edge n T := (⟨j-1, by omega⟩, ⟨g, by omega⟩, ⟨h, by omega⟩)
  have ht : treeKernel n N b B T s a = kernel n N D B j (2^g) h := by
    change kernel n N D B (j-1+1) _ _ = _
    rw [Nat.sub_add_cancel hj1]
  rw [← ht] at hx
  obtain ⟨hx1,hx2,hx3⟩ := hx
  have hdeg : 2*2^s ≤ 2^t := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hst
  obtain ⟨p,hzero,hpos⟩ := q.transfer hk (Nat.succ_le_of_lt (by positivity)) (hdeg.trans hd) hB
    (by omega) (hdeg.trans_lt hJ) (treeKernel n N b B T s a) (hr a) x hx1 hx2
  rw [pow_succ' (2:ℕ) s, hDsucc]
  refine ⟨a,p,?_,?_⟩
  · intro i hi
    apply hzero i
    rw [ht]
    exact hsupp hDN q.z hs i hi
  · have hgr : 2^g ≤ r := by
      rcases hx3 with e | e
      · have h3 := step_precision hn hDH
        exact ((p.upper h1 (show 3*2^g+2 ≤ H by omega) x).not_ge hpos).elim
      · exact e
    exact lower_mono h1 hgr ⟨x,hpos⟩

end Scales.Convolution.Lift
