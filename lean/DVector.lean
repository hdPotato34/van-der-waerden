import DVectorPuncture
import DVectorTable

/-!
# Vector predictions on a punctured cube

`punctured` is the sharp form of the grid lemma in §2. The proof gives
one set of weights shared across outputs, selecting the greatest rounded
discrepancy at each cell. At resolution 2η/15 and learning rate η/3 the
gain is at least 2η²/15 if every cell has mean maximum error above η.
The array log-cardinality per cell is at most η²/8. This gives the stated
side length without paying a factor for the number of outputs. The
punctured alphabet groups each non-root cell at its unique active vertex.

`table` gives a uniform alphabet for the common approximation theorem.
The decoder ignores the pure shift labels. Its first coordinate is also
the scalar test stored in the table.
-/
noncomputable section
namespace Scales.Double.VectorGrid
open Grid Real Finset
open scoped BigOperators Classical

variable {s p a : ℕ} {U : Type} [AddCommGroup U] [Fintype U]
  {B : Fin s → Type} [∀ i, Fintype (B i)] {M ε : ℝ}

theorem uniform_budget (s : ℕ) (ha : 1 ≤ a) (hm : 1 ≤ M)
    (he : 0 < ε) (he' : ε ≤ 1/2) :
    (side M (ε/2):ℝ)^s * a * log (8/(ε/2)) ≤ ((2+M+a)/ε)^((s+2)^3) := by
  let X := (2+M+a)/ε
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hε : 2 ≤ 1/ε := (le_div_iff₀ he).mpr (by linarith)
  have hX : 8 ≤ X := by
    unfold X
    rw [le_div_iff₀ he]
    linarith
  have hx : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hv : 1/ε ≤ X :=
    div_le_div_of_nonneg_right (by linarith : (1:ℝ) ≤ 2+M+a) he.le
  have hb : 2+M+a ≤ X := by
    unfold X
    rw [div_eq_mul_one_div]
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hM : M ≤ X := by linarith
  have hA : (a:ℝ) ≤ X := by linarith
  have hm0 : 0 < M := by linarith
  have h64 : 64 ≤ X^2 :=
    (by norm_num : (64:ℝ) ≤ 8^2).trans (pow_le_pow_left₀ (by norm_num) hX _)
  have hq : (side M (ε/2):ℝ) ≤ X^5 := by
    have hq1 : 8*M/(ε/2)^2 ≤ 32*X*X^2 := by
      rw [show 8*M/(ε/2)^2 = 32*M*(1/ε)^2 by ring]
      gcongr
    have hq2 : (side M (ε/2):ℝ) < 8*M/(ε/2)^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hq1,hq2,show 1 ≤ X^3 from one_le_pow₀ hx,
      mul_le_mul_of_nonneg_right h64 (show 0 ≤ X^3 by positivity)]
  have hl : log (8/(ε/2)) ≤ X^3 := by
    have hu : 16*(1/ε) ≤ X^2*X :=
      mul_le_mul (by linarith) hv (by positivity) (by positivity)
    linarith only [hu,log_le_sub_one_of_pos (show 0 < 8/(ε/2) by positivity),
      show 8/(ε/2) = 16*(1/ε) by ring]
  calc
    _ ≤ (X^5)^s * X * X^3 := by
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hq _) hA
        (by positivity) (by positivity)) hl
        (log_nonneg ((one_le_div (by positivity)).mpr (by linarith))) (by positivity)
    _ = X^(5*s+1+3) := by rw [pow_add,pow_succ X (5*s),← pow_mul]
    _ ≤ _ := pow_le_pow_right₀ hx (by ring_nf; omega)

theorem table [NeZero p] (hs : 1 ≤ s) (ha : 1 ≤ a)
    (hm : 1 ≤ M) (he : 0 < ε) (he' : ε ≤ 1/2)
    (Y : ∀ i, ZMod p → U → B i) (v : Fin s → ZMod p → U)
    (hy : ∀ i x u z, Y i (x+z) (u+v i z) = Y i x u)
    (hb : ∑ i, log (Fintype.card (B i)) ≤ M)
    (T : (∀ i, B i) → Fin a → ℝ) (hT : ∀ w j, 0 ≤ T w j ∧ T w j ≤ 1) :
    ∃ (A : Type) (_ : Fintype A) (P : Table p s A)
      (D : (Vertex s → A) → (Vertex s → A) → Fin a → ℝ),
      log (Fintype.card A) ≤ ((2+M+a)/ε)^((s+2)^3) ∧
      (∀ b c j, 0 ≤ D b c j ∧ D b c j ≤ 1) ∧
      (𝔼 x, 𝔼 h, ‖target Y T x - output P D x h‖) ≤ ε/2 := by
  obtain ⟨A,hA,P,D,hc,hd,havg⟩ := uniform hs ha hm (show 0 < ε/2 by positivity)
    (by linarith) Y v hy hb T hT
  exact ⟨A,hA,P,D,hc.trans (uniform_budget s ha hm he he'),hd,havg⟩

#print axioms punctured
#print axioms table
end Scales.Double.VectorGrid
