import DEntSmooth
import DDelete
import Admissible

/-!
# Actual supports on the parameter grid

The witness families are precisely the admissible spectra of cube
indicators. The common letter on a grid uses one copy per node and
per component, because each bit chooses one of the two axes.
-/

noncomputable section
namespace Scales.Double.Entropy
open Scales.Double.Delete Finset Scales.Upper.Fourier
open scoped ComplexConjugate

variable {p : ℕ} [NeZero p] {A B : Type} [Fintype A] [Fintype B]
local notation "F" => ZMod p
variable {μ : ZMod p × A → ℝ} {j : ℕ}

open scoped Classical BigOperators
open Real Scales.Upper

def support (q : A → B → F → ℝ) : Finset F :=
  univ.filter fun r => ∃ i k, fourier (q i k) r ≠ 0

variable {n k : ℕ}
abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Letters {n : ℕ} (C : Bits n → Type) := (ω : Bits n) → C ω

variable {C : Bits n → Type} [∀ ω, Fintype (C ω)]
variable (φ : ∀ ω, ZMod p → C ω) (b : (Fin n → ZMod p) → ZMod p → B)

def left (y : Fin n → F) (z : F) : Letters C :=
  fun ω => φ ω (z + CubeDefs.offset y ω)

def gridPoly (M α : ℝ) (y : Fin n → F) := polynomial (left φ y) (b y) M α

def spectrum (M α : ℝ) (y : Fin n → F) : Finset F :=
  support (gridPoly φ b M α y)

def witness (i : Letters C) (y : Fin n → F) := fourier (flag (left φ y) i)

omit [∀ ω, Fintype (C ω)] in
theorem witness_admissible (i : Letters C) : Admissible.IsAdmissible (witness φ i) := by
  let f (ω : Bits n) (x : F) : ℂ := if φ ω x = i ω then 1 else 0
  have h : witness φ i = fun y => coeff (CubeSplit.full f y) := by
    funext y
    unfold witness fourier
    congr 1
    funext x
    by_cases he : left φ y x = i
    · rw [flag, ite_eq_left he, Complex.ofReal_one, CubeSplit.full]
      symm
      exact prod_eq_one fun ω _ => ite_eq_left (congrFun he ω)
    · rw [flag, ite_eq_right he, Complex.ofReal_zero, CubeSplit.full]
      symm
      obtain ⟨ω,hω⟩ := Function.ne_iff.mp he
      exact prod_eq_zero (mem_univ ω) (ite_eq_right hω)
  rw [h]
  exact Admissible.cube (fun _ _ => by unfold f; split <;> simp)

theorem spectrum_witness (M α : ℝ) (y : Fin n → F) (r : F)
    (hr : r ∈ spectrum φ b M α y) :
    1/2 ≤ ‖mult (kernel (mark (left φ y)) (probes M α)) r‖ ∧
    ∃ i, threshold M α ≤ ‖witness φ i y r‖ := by
  obtain ⟨i,k,h⟩ := (mem_filter.mp hr).2
  have hh := approx_support (left φ y) (b y) _ _ _ i k r h
  exact ⟨hh.1, i, hh.2⟩

omit [NeZero p] in
theorem offset_replace (y : Fin n → F) (i : Fin n) (t : F) (ω : Bits n) :
    CubeDefs.offset (Function.update y i t) ω =
      CubeDefs.offset (Function.update y i 0) ω + (if ω i then t else 0) := by
  unfold CubeDefs.offset
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ
    (fun j => if ω j then Function.update y i 0 j else 0) (mem_univ i)]
  simp only [Function.update_self, ite_self, add_zero]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1, Function.update_of_ne (mem_erase.mp hj).1]

def common (i : Fin n) (y : Fin n → F) (u v : Fin (k+1) → F) (z : F) :
    Fin (k+1) → Letters C :=
  fun l ω => φ ω (z + CubeDefs.offset (Function.update y i 0) ω +
    (if ω i then v l else u l))

def recover (i : Fin n) (c : Cell k) (a : Fin (k+1) → Letters C) : Letters C :=
  fun ω => a (if ω i then c.1 else c.2) ω

omit [NeZero p] [∀ ω, Fintype (C ω)] in
theorem recover_eq (i : Fin n) (y : Fin n → F) (u v : Fin (k+1) → F) (c : Cell k) (z : F) :
    left φ (grid i y u v c) (z+u c.2) = recover i c (common φ i y u v z) := by
  funext ω
  simp only [left, grid, offset_replace y i (v c.1 - u c.2), recover, common]
  congr 1
  cases ω i <;> simp <;> abel

theorem grid_rank {M α : ℝ} (hM : log (Fintype.card (Letters C)) ≤ M)
    (i : Fin n) (y : Fin n → F) (u v : Fin (k+1) → F) :
    (Delete.rank (pool (spectrum φ b M α) (grid i y u v)) : ℝ) ≤
      16 * probes M α * M * (k+1:ℝ) := by
  apply le_trans (mark_rank (common φ i y u v) (probes M α) ?_)
  · rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_one,
      mul_comm (k+1:ℝ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity)) (by positivity)
  · intro r hr
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp hr
    exact (spectrum_witness φ b M α _ r hc).1.trans
      (refine_mult (recover_eq φ i y u v c) _ r)

omit [NeZero p] in
theorem log_letters (φ : ∀ ω, F → C ω) :
    log (Fintype.card (Letters C)) = ∑ ω, log (Fintype.card (C ω)) := by
  have h (ω : Bits n) : (Fintype.card (C ω):ℝ) ≠ 0 := by
    let _ : Nonempty (C ω) := ⟨φ ω 0⟩
    positivity
  unfold Letters
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (fun ω _ => h ω)]

def rankBound (M α : ℝ) := ⌈16 * probes M α * M⌉₊

theorem grid_bound {M α : ℝ} (hM : log (Fintype.card (Letters C)) ≤ M) (k : ℕ) :
    GridBound (spectrum φ b M α) (rankBound M α) k := by
  intro i y u v t ht hd
  have he : (t.card:ℝ) ≤ (rankBound M α:ℝ) * (k+1:ℝ) :=
    (Nat.cast_le.mpr ((basis_spec _).2.2 _ ht hd)).trans
      ((grid_rank φ b hM i y u v).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)))
  exact_mod_cast he

theorem single_bound {M α : ℝ} (hM : log (Fintype.card (Letters C)) ≤ M)
    (y : Fin n → F) : DimLE (spectrum φ b M α y) (rankBound M α) := by
  have hh : (Delete.rank (spectrum φ b M α y) : ℝ) ≤ (rankBound M α:ℝ) :=
    (mark_rank (left φ y) (probes M α) (fun r hr => (spectrum_witness φ b M α y r hr).1)).trans
      ((mul_le_mul_of_nonneg_left hM (by positivity)).trans (Nat.le_ceil _))
  exact fun t ht hd => ((basis_spec _).2.2 _ ht hd).trans (Nat.cast_le.mp hh)

#print axioms smooth_error
#print axioms smooth_mass
#print axioms grid_bound
#print axioms single_bound
#print axioms witness_admissible
#print axioms spectrum_witness

end Scales.Double.Entropy
