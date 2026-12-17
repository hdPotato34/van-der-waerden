import LBranch
import LHSpec

/-! Statement of the multiplicity bound for the finite measurement tree. -/
noncomputable section
namespace Scales.Convolution

open Hankel

abbrev Edge (n T : ℕ) := Fin n × Fin (T+1) × Fin (300*n+1)

def treeKernel (n N b B T : ℕ) (s : ℕ) (a : Edge n T) : Ambient n N → ℤ :=
  kernel n N (5^s*b) B (a.1.val+1) (2^a.2.1.val) a.2.2.val

def Multiplicity : Prop :=
  ∀ {n N b B H k t T : ℕ} [NeZero N]
    (_hk : 2 ≤ k) (_hn : 0 < n) (_hb : 2 ≤ b) (_hd : 2^t ≤ b)
    (_hN : 5^t*b ≤ N) (_hH : 100*n*(5^t*b)+2 ≤ H)
    (_hB : k^(100*b^2) ≤ B) (_hK : (2*n*(5^t*b)^n+2)^8 ≤ B)
    (_hT : (b^n)^t ≤ 2^T) (_hD : 5^t*b ≤ 2^T)
    (x : Fin k → Ambient n N → ℝ)
    (J : Finset (Fin k))
    (_hs : ∀ j ∈ J, ∀ i, ¬ (∀ v, (i v).val < b) → x j i = 0)
    (_ha : ∃ a c : Ambient n N → ℝ, ∀ j ∈ J, ∀ i, x j i = Int.fract (a i + c i * (j.val : ℝ)))
    (_hsep : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → ∃ i, 1 / (2*(B:ℝ)^((b^n)^t)) ≤ |x j i - x l i|)
    (_hrec : ∀ p : List (Edge n T), p.length ≤ t → ∀ j ∈ J, ∀ l ∈ J,
      record B H (branch (treeKernel n N b B T) (x j) p) =
      record B H (branch (treeKernel n N b B T) (x l) p)),
    J.card ≤ 2^t

end Scales.Convolution
