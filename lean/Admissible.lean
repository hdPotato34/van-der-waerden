import Fourier
import CubeSplit

/-!
# Admissible spectra

The primary variable is uniform. A second finite variable has a fixed
subprobability law, with unused mass interpreted as a zero summand.
On a coordinate line the action shifts the primary variable and acts
on the corresponding fibers by weight-preserving permutations.
-/

noncomputable section
namespace Scales.Upper.Admissible
open Finset Fourier
open scoped BigOperators ComplexConjugate

variable {p n : ℕ} [NeZero p]
local notation "F" => ZMod p
variable {Z : Type}

structure Law (Z : Type) [Fintype Z] where
  μ : Z → ℝ
  pos : ∀ z, 0 ≤ μ z
  mass : ∑ z, μ z ≤ 1

variable [Fintype Z]

def Law.avg (P : Law Z) (f : Z → ℂ) := ∑ z, (P.μ z : ℂ) * f z

theorem Law.bound (P : Law Z) {f : Z → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) : ‖P.avg f‖ ≤ 1 := by
  unfold avg
  apply (norm_sum_le _ _).trans
  apply le_trans _ P.mass
  apply sum_le_sum
  intro z _
  rw [norm_mul, Complex.norm_of_nonneg (P.pos _)]
  exact mul_le_of_le_one_right (P.pos _) (hf _)

structure Line (p : ℕ) [NeZero p] (P : Law Z) where
  κ : ZMod p
  T : ZMod p → ZMod p → Z → Z
  zero : ∀ y z, T 0 y z = z
  add : ∀ t u y z, T t (y + κ*u) (T u y z) = T (u+t) y z
  preserve : ∀ t y z, P.μ (T t y z) = P.μ z
  A : ZMod p → Z → ℂ
  D : ZMod p → Z → ℂ
  hA : ∀ y z, ‖A y z‖ ≤ 1
  hD : ∀ y z, ‖D y z‖ ≤ 1

def Line.value {P : Law Z} (L : Line p P) (t y : ZMod p) (z : Z) :=
  L.A y z * L.D (y + L.κ*t) (L.T t y z)

structure Model (p n : ℕ) [NeZero p] (P : Law Z) where
  f : (Fin n → ZMod p) → ZMod p → Z → ℂ
  bound : ∀ h y z, ‖f h y z‖ ≤ 1
  line : (Fin n → ZMod p) → Fin n → Line p P
  factor : ∀ h i t y z, f (Function.update h i t) y z = (line h i).value t y z

variable {P : Law Z}

def Model.spectrum (m : Model p n P) (h : Fin n → F) :=
  coeff (fun y => P.avg (m.f h y))

def IsAdmissible (c : (Fin n → F) → F → ℂ) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (P : Law Z) (m : Model p n P), c = m.spectrum

theorem mass {c : (Fin n → F) → F → ℂ} (hc : IsAdmissible c) (h : Fin n → F) :
    ∑ r, ‖c h r‖^2 ≤ 1 := by
  obtain ⟨Z, _, P, m, rfl⟩ := hc
  exact Fourier.mass fun y => P.bound (m.bound h y)

omit [NeZero p] in
theorem cons_update (h : Fin n → F) (i : Fin n) (t x : F) :
    Fin.cons x (Function.update h i t) =
      Function.update (Fin.cons x h : Fin (n+1) → F) i.succ t := by
  funext j
  cases j using Fin.cases with
  | zero => simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
  | succ j =>
    by_cases hj : j = i
    · subst j; simp
    · simp [Function.update_of_ne hj, Function.update_of_ne (Fin.succ_injective _ |>.ne hj)]

theorem slice {c : (Fin (n+1) → F) → F → ℂ} (hc : IsAdmissible c) (x : F) :
    IsAdmissible (fun h => c (Fin.cons x h)) := by
  obtain ⟨Z, inst, P, m, rfl⟩ := hc
  let m' : Model p n P := {
    f := fun h => m.f (Fin.cons x h)
    bound := fun h => m.bound (Fin.cons x h)
    line := fun h i => m.line (Fin.cons x h) i.succ
    factor := fun h i t y z => by rw [cons_update, m.factor]
  }
  exact ⟨Z, inst, P, m', rfl⟩

omit [NeZero p] in
private theorem offset_update (h : Fin n → F) (i : Fin n) (t : F) (ω : Fin n → Bool) :
    CubeDefs.offset (Function.update h i t) ω =
      CubeDefs.offset (Function.update h i 0) ω + (if ω i then t else 0) := by
  unfold CubeDefs.offset
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ
    (fun j => if ω j then Function.update h i 0 j else 0) (mem_univ i)]
  simp only [Function.update_self, ite_self, add_zero]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1, Function.update_of_ne (mem_erase.mp hj).1]

private def point : Law Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

private def part (f : (Fin n → Bool) → F → ℂ) (h : Fin n → F) (i : Fin n) (b : Bool)
    (y : F) := ∏ ω, if ω i = b then
      f ω (y + CubeDefs.offset (Function.update h i 0) ω) else 1

omit [NeZero p] in
private theorem part_bound {f : (Fin n → Bool) → F → ℂ} (hf : ∀ ω y, ‖f ω y‖ ≤ 1)
    (h : Fin n → F) (i : Fin n) (b : Bool) (y : F) : ‖part f h i b y‖ ≤ 1 := by
  rw [part, norm_prod]
  apply prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro ω _
  split
  · exact hf _ _
  · simp

theorem cube {f : (Fin n → Bool) → F → ℂ} (hf : ∀ ω y, ‖f ω y‖ ≤ 1) :
    IsAdmissible (fun h => coeff (CubeSplit.full f h)) := by
  let L (h : Fin n → F) (i : Fin n) : Line p point := {
    κ := 1
    T := fun _ _ z => z
    zero := fun _ _ => rfl
    add := fun _ _ _ _ => rfl
    preserve := fun _ _ _ => rfl
    A := fun y _ => part f h i false y
    D := fun y _ => part f h i true y
    hA := fun y _ => part_bound hf _ _ _ y
    hD := fun y _ => part_bound hf _ _ _ y
  }
  let m : Model p n point := {
    f := fun h y _ => CubeSplit.full f h y
    bound := fun h y _ => by
      rw [CubeSplit.full, norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun ω _ => hf _ _)
    line := L
    factor := fun h i t y z => by
      simp only [CubeSplit.full, Line.value, L, part, ← prod_mul_distrib, one_mul]
      apply prod_congr rfl
      intro ω _
      rw [offset_update]
      cases ω i <;> simp [add_assoc, add_comm, add_left_comm]
  }
  refine ⟨Unit, inferInstance, point, m, ?_⟩
  funext h
  simp [Model.spectrum, Law.avg, m, point]

#print axioms cube
#print axioms slice
#print axioms mass

end Scales.Upper.Admissible
