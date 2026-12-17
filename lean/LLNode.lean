import LLScalar
import LBranch

/-! One step of the lifting argument, for a general finite abelian indexing group. -/
noncomputable section
namespace Scales.Convolution.Lift
open Polynomial Finset

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {k d b B H : ℕ} {J : Finset (Fin k)} {y : Fin k → G → ℝ}

def polyQuad (T : G → ℤ) (P : G → ℝ[X]) : G → ℝ[X] :=
  starSum (starSum (fun i => C (T i : ℝ)) P) P

theorem degree_polyQuad (T : G → ℤ) (P : G → ℝ[X]) (hp : ∀ i, (P i).natDegree ≤ d)
    (i : G) : (polyQuad T P i).natDegree ≤ 2*d := by
  rw [two_mul]
  apply natDegree_sum_le_of_forall_le
  intro j _
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (hp _))
  exact natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_le _ _).trans (hp _)

theorem top_polyQuad (T : G → ℤ) (P : G → ℝ[X]) (hp : ∀ i, (P i).natDegree ≤ d)
    (i : G) : (polyQuad T P i).coeff (2*d) = quad T (fun j => (P j).coeff d) i := by
  unfold polyQuad quad starSum
  rw [two_mul, finsetSum_coeff]
  apply sum_congr rfl
  intro j _
  have he : (∑ l : G, C (T l : ℝ) * P (j-l)).natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_le _ _).trans (hp _)
  rw [coeff_mul_add_eq_of_natDegree_le he (hp _)]
  simp only [finsetSum_coeff, coeff_C_mul]

theorem eval_polyQuad (T : G → ℤ) (P : G → ℝ[X]) (i : G) (x : ℝ) :
    (polyQuad T P i).eval x = quad T (fun j => (P j).eval x) i := by
  simp only [polyQuad, quad, starSum, eval_finsetSum, eval_mul, eval_C]

/-- A polynomial lift of a vector of coordinates on a set of slots. -/
structure Node (J : Finset (Fin k)) (y : Fin k → G → ℝ) (d B H : ℕ) where
  P : G → ℝ[X]
  deg : ∀ i, (P i).natDegree ≤ d
  val : ∀ j ∈ J, ∀ i, (P i).eval (j.val : ℝ) = y j i
  small : ∀ i, |(P i).coeff d| ≤ (B:ℝ) / (B:ℝ)^H

def Node.z (q : Node J y d B H) (i : G) : ℝ := (q.P i).coeff d

omit [AddCommGroup G] [Fintype G] in
theorem node_of_poly (hk : 2 ≤ k) (hd : 1 ≤ d) (hdb : d ≤ b)
    (hB : k^(100*b^2) ≤ B) (hH : 2 ≤ H) (hJ : d < J.card)
    (P : G → ℝ[X]) (hp : ∀ i, (P i).natDegree ≤ d)
    (hf : ∀ j ∈ J, ∀ i, y j i = Int.fract ((P i).eval (j.val : ℝ)))
    (hr : ∀ j ∈ J, ∀ l ∈ J, record B H (y j) = record B H (y l)) :
    ∃ q : Node J y d B H, ∀ i, |(P i).coeff d| ≤ 2/(B:ℝ)^2 → q.z i = (P i).coeff d := by
  have hh := fun i => lift_coordinate hk hd hdb hB hH J hJ (fun j => y j i) (P i) (hp i)
    (fun j hj => hf j hj i) (fun j hj l hl => congrFun (hr j hj l hl) i)
  choose Q hq hv hs he using hh
  exact ⟨⟨Q,hq,fun j hj i => hv i j hj,hs⟩, he⟩

omit [AddCommGroup G] [Fintype G] in
theorem node_of_affine (hk : 2 ≤ k) (hb : 1 ≤ b)
    (hB : k^(100*b^2) ≤ B) (hH : 2 ≤ H) (hJ : 1 < J.card)
    (ha : ∃ a c : G → ℝ, ∀ j ∈ J, ∀ i, y j i = Int.fract (a i + c i * (j.val : ℝ)))
    (hr : ∀ j ∈ J, ∀ l ∈ J, record B H (y j) = record B H (y l)) :
    Nonempty (Node J y 1 B H) := by
  obtain ⟨a,c,hac⟩ := ha
  let P : G → ℝ[X] := fun i => C (a i) + C (c i) * X
  have hp : ∀ i, (P i).natDegree ≤ 1 := by
    intro i
    exact (natDegree_add_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  obtain ⟨q,_⟩ := node_of_poly hk le_rfl hb hB hH hJ P hp
    (fun j hj i => by simpa [P] using hac j hj i) hr
  exact ⟨q⟩

omit [AddCommGroup G] [Fintype G] in
theorem Node.support (q : Node J y d B H) (hJ : d < J.card)
    (i : G) (hi : ∀ j ∈ J, y j i = 0) : q.z i = 0 := by
  have hq := zero_of_eval_nodes J slot slot_injective (q.P i) ((q.deg i).trans_lt hJ)
    (fun j hj => (q.val j hj i).trans (hi j hj))
  rw [Node.z, hq, coeff_zero]

theorem Node.next (q : Node J y d B H) (hk : 2 ≤ k) (hd : 1 ≤ d) (hdb : 2*d ≤ b)
    (hB : k^(100*b^2) ≤ B) (hH : 2 ≤ H) (hJ : 2*d < J.card)
    (T : G → ℤ)
    (hr : ∀ j ∈ J, ∀ l ∈ J,
      record B H (child T (y j)) = record B H (child T (y l))) :
    ∃ r : Node J (fun j => child T (y j)) (2*d) B H, ∀ i,
      |quad T q.z i| ≤ 2/(B:ℝ)^2 → r.z i = quad T q.z i := by
  have hf : ∀ j ∈ J, ∀ i, child T (y j) i = Int.fract ((polyQuad T q.P i).eval (j.val : ℝ)) := by
    intro j hj i
    rw [eval_polyQuad, show (fun l => (q.P l).eval (j.val : ℝ)) = y j from funext (q.val j hj)]
    rfl
  obtain ⟨r,h⟩ := node_of_poly hk (by omega) hdb hB hH hJ (polyQuad T q.P)
    (degree_polyQuad T q.P q.deg) hf hr
  refine ⟨r,fun i => ?_⟩
  have e := h i
  rw [top_polyQuad T q.P q.deg] at e
  exact e

end Scales.Convolution.Lift
