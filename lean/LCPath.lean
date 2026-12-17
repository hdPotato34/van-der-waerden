import LCCost
import LCFibre
import LLabel

/-! Encode the observations on one branch by induction over its
chronological list of kernels. A node consumes one floor vector,
including its integer carries. -/
noncomputable section
namespace Scales.Convolution.Carry
open Finset
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {b : I → ℕ}

open Pinning

def walk (x : G → ℝ) : List (G → ℤ) → G → ℝ
  | [] => x
  | T :: ts => walk (child T x) ts

theorem walk_last (ts : List (G → ℤ)) (T : G → ℤ) (x : G → ℝ) :
    walk x (ts ++ [T]) = child T (walk x ts) := by
  induction ts generalizing x with
  | nil => rfl
  | cons S ss ih => simp only [List.cons_append,walk,ih]

variable {A : Type}
def kernels (T : ℕ → A → G → ℤ) : List A → List (G → ℤ)
  | [] => []
  | a :: p => kernels T p ++ [T p.length a]

omit [AddCommGroup G] [Fintype G] in
theorem kernels_length (T : ℕ → A → G → ℤ) (p : List A) :
    (kernels T p).length = p.length := by
  induction p <;> simp_all [kernels]

theorem kernels_walk (T : ℕ → A → G → ℤ) (x : G → ℝ) (p : List A) :
    walk x (kernels T p) = branch T x p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [kernels,walk_last,ih,branch]

variable {X : Type} {P : Basis I G k} {M U v s t B H : ℕ}

theorem observe_cost (hm : 2 ≤ M) (hk : k ≤ M)
    (ha : Fintype.card (Slot b) * Fintype.card G ≤ v) (hv : v ≤ M)
    (hu : B^H ≤ M) (hP : Small P b M)
    (L : X → Slot b → G → ℝ) (hL : ∀ x, Bounded (L x)) :
    Coded (fun x => observe P B H (L x)) (M^(10*v)) := by
  have hg : Fintype.card G ≤ M :=
    (Nat.le_mul_of_pos_left _ (Fintype.card_pos (α:=Slot b))).trans (ha.trans hv)
  refine (coded_raw hP (B^H) L hL).mono ?_
  rw [pow_mul M]
  exact (Nat.pow_le_pow_left (size_le hm hk hg (ha.trans hv) hu) _).trans
    (Nat.pow_le_pow_right (pow_pos (by omega : 0 < M) _) ha)

theorem descend {y : X → Fin k → G → ℝ} {L : X → Slot b → G → ℝ}
    (hy : ∀ x j i, y x j i = Int.fract (raw P b (L x) j i))
    (hB : 0 < B) (T : G → ℤ) (x : X) (z : X)
    (he : observe P B H (L z) = observe P B H (L x)) :
    Representation (P.extend (carry P b (L x))) (next b) (fun j => child T (y z j)) :=
  child_rep P T (L z) (carry P b (L x)) (read_carry hB he.symm) (y z) (hy z)

set_option maxHeartbeats 600000 in
theorem code_path (ts : List (G → ℤ)) (y : X → Fin k → G → ℝ)
    (hs : s + ts.length ≤ t)
    (hI : Fintype.card I = s+2) (hb : Fintype.card (Slot b) ≤ types s)
    (hm : 2 ≤ M) (hk : k ≤ M) (hu : B^H ≤ M) (hB : 0 < B)
    (hv : Fintype.card G * types t ≤ M)
    (hP : Small P b M) (hy : ∀ x, Representation P b (y x)) :
    Coded (fun x (j : Fin k) => record B H (walk (y x j) ts))
      (M^(allowance ts.length*(Fintype.card G * types t))) := by
  induction ts generalizing X I s M with
  | nil =>
    choose L hL h using fun x => (hy x).norm
    have ha : Fintype.card (Slot b)*Fintype.card G ≤ Fintype.card G*types t := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hb.trans (types_mono (by simpa using hs)))
    refine ((observe_cost hm hk ha hv hu hP L hL).mono
      (Nat.pow_le_pow_right (by omega : 0 < M)
        (Nat.mul_le_mul_right _ (by decide : 10 ≤ allowance 0)))).determines ?_
    intro x z e
    funext j i
    change ⌊(B:ℝ)^H*y x j i⌋ = ⌊(B:ℝ)^H*y z j i⌋
    rw [h,h]
    exact read_record hB e j i
  | cons T ts ih =>
    choose L hL h using fun x => (hy x).norm
    have ha : Fintype.card (Slot b)*Fintype.card G ≤ Fintype.card G*types t := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hb.trans (types_mono (by omega)))
    have hc := observe_cost hm hk ha hv hu hP L hL
    have hM : M ≤ M^16 := Nat.le_self_pow (by decide) M
    apply Coded.mono _ (work (h:=ts.length) (by omega : 0 < M))
    refine by_fibre hc (fun x => ?_)
    let Y := {z : X // observe P B H (L z) = observe P B H (L x)}
    let y' := fun (z : Y) j => child T (y z.val j)
    have hs' : s+1 + ts.length ≤ t := by rw [List.length_cons] at hs;omega
    have hi : Fintype.card (Option I) = s+1+2 := by rw [Fintype.card_option,hI]
    have hP' := small_carry hm (ha.trans hv) hP (hL x)
    exact ih y' hs' hi (types_next hI hb) (hm.trans hM) (hk.trans hM)
      (hu.trans hM) (hv.trans hM) hP' (fun z => descend h hB T x z.val z.property)


end Scales.Convolution.Carry
