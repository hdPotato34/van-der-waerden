import DGridArray

/-! Freezing the grid offsets gives a table on binary addresses. -/
noncomputable section
namespace Scales.Double.Grid
open Real Finset Scales.Upper.CubeDefs
open scoped BigOperators Classical

variable {s q : ℕ} {G C : Type} [AddCommGroup G]

def active (i j : Cell s q) : Fin s → Bool := fun k => decide (j k ≠ i k)

lemma active_ne (i j : Cell s q) (hne : j ≠ i) : active i j ≠ fun _ => false := by
  intro h
  apply hne
  funext k
  have hh := congrFun h k
  simpa [active] using hh

def shift (i : Cell s q) (h : Fin s → G) : Nodes s q G :=
  fun k l => if l ≠ i k then h k else 0

def sample (i : Cell s q) (h : Fin s → G) (z : Nodes s q G) (x : G) :=
  (z + shift i h, x - base z i)

lemma pt_sample (i j : Cell s q) (h : Fin s → G) (z : Nodes s q G) (x : G) :
    pt j (sample i h z x) = (x + offset h (active i j)) + (base z j - base z i) := by
  simp only [pt, sample, base, shift, offset, active, Pi.add_apply, decide_eq_true_eq, sum_add_distrib]
  abel

lemma pt_root (i : Cell s q) (h : Fin s → G) (z : Nodes s q G) (x : G) :
    pt i (sample i h z x) = x := by
  rw [pt_sample]
  simp [active, offset]

def sampleEquiv (i : Cell s q) (h : Fin s → G) : Equiv.Perm (Nodes s q G × G) where
  toFun a := sample i h a.1 a.2
  invFun b := (b.1 - shift i h, b.2 + base (b.1 - shift i h) i)
  left_inv a := by simp [sample]
  right_inv b := by simp [sample]

def letters (i : Cell s q) (z : Nodes s q G) (label : G → C) (x : G) (j : Cell s q) :=
  label (x + (base z j - base z i))

variable [Fintype G]

theorem freeze (i : Cell s q) (F : G → ℝ) (label : G → C)
    (D : Nodes s q G × G → ℝ) (hd : ∀ x, 0 ≤ D x ∧ D x ≤ 1)
    (hs : ∀ x y, (∀ j, j ≠ i → label (pt j x) = label (pt j y)) → D x = D y)
    {ε : ℝ} (he : (𝔼 x, |F (pt i x) - D x|) ≤ ε) :
    ∃ (φ : G → Cell s q → C) (P : G → (Fin s → G) → ℝ),
      (∀ x h, 0 ≤ P x h ∧ P x h ≤ 1) ∧
      (∀ x h y k, (∀ ω : Fin s → Bool, ω ≠ (fun _ => false) →
          φ (x + offset h ω) = φ (y + offset k ω)) → P x h = P y k) ∧
      (𝔼 x, 𝔼 h, |F x - P x h|) ≤ ε := by
  have hb (h : Fin s → G) :
      (𝔼 z, 𝔼 x, |F x - D (sample i h z x)|) ≤ ε := by
    let f : Nodes s q G × G → ℝ := fun a => |F (pt i a) - D a|
    have h₀ := Fintype.expect_equiv (sampleEquiv i h)
      (fun a => |F a.2 - D (sample i h a.1 a.2)|) f (by
        intro a
        change _ = |F (pt i (sample i h a.1 a.2)) - _|
        rw [pt_root]; rfl)
    rw [← univ_product_univ, expect_product] at h₀
    exact h₀.le.trans he
  have hav := expect_le univ_nonempty (fun h _ => hb h)
  rw [expect_comm] at hav
  obtain ⟨z,_,hz⟩ := exists_le_of_expect_le univ_nonempty hav
  refine ⟨letters i z label, fun x h => D (sample i h z x), fun _ _ => hd _, ?_, ?_⟩
  · intro x h y k hxy
    apply hs
    intro j hj
    rw [pt_sample, pt_sample]
    exact congrFun (hxy _ (active_ne i j hj)) j
  · rw [expect_comm]
    exact hz

#print axioms freeze
end Scales.Double.Grid
