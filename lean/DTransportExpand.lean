import DTransportKernel
import Mathlib.Algebra.BigOperators.Fin

/-! Ambient expansion from changing the coordinates of a random displacement
one at a time. This avoids Fourier analysis and any prime-modulus assumption. -/

noncomputable section
namespace Scales.Double.Transport.Walk
open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] {n : ℕ}

private def segment (z : Box G n) (t : ℕ) (j : Fin n) := if j.val < t then z j else 0

private theorem segment_succ (z : Box G n) (i : Fin n) :
    segment z (i.val+1) = segment z i.val + jump i (z i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [segment,jump]
  · have h' : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [segment,jump,h',h]

private theorem path_cut (A : Finset (Box G n)) (x z : Box G n) :
    cut A x (x+z) ≤ ∑ i : Fin n,
      cut A (x + segment z i.val) (x + segment z i.val + jump i (z i)) := by
  have hnn (a b : Box G n) : 0 ≤ cut A a b := by unfold cut; split_ifs <;> norm_num
  by_cases ha : x ∈ A ∧ x+z ∉ A
  · have hex : ∃ i : Fin n, x + segment z i.val ∈ A ∧ x + segment z (i.val+1) ∉ A := by
      by_contra! hn
      have hall (k : ℕ) (hk : k ≤ n) : x + segment z k ∈ A := by
        induction k with
        | zero =>
          have : segment z 0 = 0 := by funext j; simp [segment]
          simpa [this] using ha.1
        | succ k ih => exact hn ⟨k,hk⟩ (ih (by omega))
      have : segment z n = z := by funext j; simp [segment,j.isLt]
      exact ha.2 (by simpa [this] using hall n le_rfl)
    obtain ⟨i,hi,hi'⟩ := hex
    rw [segment_succ, ← add_assoc] at hi'
    apply le_trans _ (single_le_sum
      (f := fun j : Fin n => cut A (x + segment z j.val) (x + segment z j.val + jump j (z j)))
      (fun _ _ => hnn _ _) (mem_univ i))
    simp [cut,ha,hi,hi']
  · have hz : cut A x (x+z) = 0 := by
      unfold cut
      split_ifs <;> first | rfl | tauto
    rw [hz]
    exact sum_nonneg fun _ _ => hnn _ _

variable [Fintype G]

private theorem axis (i : Fin n) (f : G → ℝ) :
    (Fintype.card G : ℝ)*(∑ z : Box G n, f (z i)) =
      Fintype.card (Box G n) * ∑ g, f g := by
  calc
    _ = ∑ g : G, ∑ z : Box G n, f ((z + jump i g) i) := by
      conv_lhs => rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
      apply sum_congr rfl
      intro g _
      exact (Equiv.sum_comp (Equiv.addRight (jump i g)) (fun z => f (z i))).symm
    _ = _ := by
      rw [sum_comm]
      have he (z : Box G n) : ∑ g : G, f ((z + jump i g) i) = ∑ g, f g := by
        simpa [jump] using Equiv.sum_comp (Equiv.addLeft (z i)) f
      simp only [he, sum_const,card_univ,nsmul_eq_mul]

private theorem edge_count (A : Finset (Box G n)) (i : Fin n) :
    (Fintype.card G:ℝ) * (∑ z : Box G n, ∑ x : Box G n,
      cut A (x + segment z i.val) (x + segment z i.val + jump i (z i))) =
      Fintype.card (Box G n) * ∑ g : G, ∑ x, cut A x (shift (i,g) x) := by
  rw [← axis i (fun g => ∑ x, cut A x (shift (i,g) x))]
  congr 1
  apply sum_congr rfl
  intro z _
  exact Equiv.sum_comp (Equiv.addRight (segment z i.val))
    (fun x => cut A x (shift (i,z i) x))

private theorem total_cut {X : Type} [Fintype X] [AddCommGroup X] (A : Finset (X)) :
    (∑ z : X, ∑ x, cut A x (x+z)) = (A.card:ℝ)*(univ \ A).card := by
  rw [sum_comm]
  have h (x : X) : ∑ z, cut A x (x+z) = ∑ y, cut A x y :=
    Equiv.sum_comp (Equiv.addLeft x) (cut A x)
  simp only [h]
  have he : ∀ x, ∑ y, cut A x y = if x ∈ A then ((univ \ A).card:ℝ) else 0 := by
    intro x
    by_cases hx : x ∈ A
    · simp [cut,hx,sdiff_eq_filter,← sum_boole]
    · simp [cut,hx]
  simp only [he, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,nsmul_eq_mul]

/-- Uniform coordinate refresh satisfies the full ambient cut inequality. -/
theorem refresh_expands [NeZero n] :
    Expands (kernel (shift (G:=G) (n:=n))) n := by
  intro A
  apply le_of_mul_le_mul_left _ (pos_card G)
  rw [← total_cut A]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun z _ => sum_le_sum (fun x _ => path_cut A x z))) (pos_card G).le)
  have hs (f : Box G n → Box G n → Fin n → ℝ) :
      (∑ z, ∑ x, ∑ i, f z x i) = ∑ i, ∑ z, ∑ x, f z x i := by
    conv_lhs => arg 2; ext; rw [sum_comm]
    rw [sum_comm]
  rw [hs, mul_sum]
  simp only [edge_count, ← mul_sum]
  rw [← Fintype.sum_prod_type', ← flow_cut, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact le_of_eq (by ring)

#print axioms refresh_expands

end Scales.Double.Transport.Walk
