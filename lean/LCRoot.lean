import LCNormalize

/-! The root has two integer parameters, a slot number and an
arbitrary extra slot statistic. The second allows staircase words. -/
noncomputable section
namespace Scales.Convolution.Carry
open Finset
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {b : I → ℕ}

def root (G : Type) [AddCommGroup G] [Fintype G] (e : Fin k → ℤ) : Basis Bool G k where
  run a j := spike (((j.val:ℤ)^(a true)) * (e j)^(a false))
  unit j := by simp
  combine a b j := by
    funext x
    rw [star_left]
    simp only [spike,Pi.add_apply,pow_add]
    split <;> ring

def two : Bool → ℕ := fun _ => 1

theorem pow_small (x : ℤ) (h : |x| ≤ (k:ℤ)) (hk : 2 ≤ k) (a : ℕ) (ha : a ≤ 1) :
    |x^a| ≤ (k:ℤ) := by
  rcases Nat.eq_zero_or_pos a with H | H
  · simp only [H,pow_zero,abs_one]
    omega
  · rwa [show a = 1 from by omega,pow_one]

theorem small_root (hk : 2 ≤ k) (e : Fin k → ℤ) (he : ∀ j, |e j| ≤ (k:ℤ)) :
    Small (root G e) two (k^2) := by
  intro a ha j x
  simp only [root,spike]
  split
  · rw [abs_mul,Nat.cast_pow,sq]
    exact mul_le_mul
      (pow_small _ (by simp) hk _ (ha true))
      (pow_small _ (he j) hk _ (ha false)) (abs_nonneg _) (by simp)
  · simp

def r₀ : Slot two := fun _ => ⟨0,Nat.succ_pos _⟩
def r₁ : Slot two := fun u => ⟨if u then 1 else 0,by cases u <;> decide⟩
def r₂ : Slot two := fun u => ⟨if u then 0 else 1,by cases u <;> decide⟩

theorem root_rep (e : Fin k → ℤ) (A C F : G → ℝ) :
    Representation (root G e) two (fun j i =>
      Int.fract (A i + C i*j.val + F i*(e j:ℝ))) := by
  let L : Slot two → G → ℝ := fun r i =>
    (if r₀ = r then A i else 0) + (if r₁ = r then C i else 0) + (if r₂ = r then F i else 0)
  refine ⟨L,fun j x => ?_⟩
  dsimp only
  rw [raw, Finset.sum_apply]
  simp only [root,lift_spike,star_left,L,mul_add,mul_ite,mul_zero,sum_add_distrib,
    sum_ite_eq,mem_univ,ite_true]
  simp [r₀,r₁,r₂,val,mul_comm]


end Scales.Convolution.Carry
