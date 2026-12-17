import DTransferFace
import DTransferSeed
import Mathlib.Algebra.BigOperators.Fin

/-! Two coordinate paths via a common connector. Orient the second path
backwards so that all edges have the same sign convention. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Transport
open scoped Classical BigOperators

variable {n N p : ℕ} {X : Type}

def first (n k : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < k

def route (u y c : Fin n → X) (j : Edge n) (b : Bool) :=
  blend (if j.1 then y else u) c (first n (if j.1 = b then j.2.val else j.2.val+1))

theorem route_off (u y c : Fin n → X) (j : Edge n) (i : Fin n) (hi : i ≠ j.2) :
    route u y c j false i = route u y c j true i := by
  have hh : i ≤ j.2 ↔ i < j.2 := by omega
  cases he : j.1 <;> simp [route,first,blend,he,hh]

theorem route_sum (u y c : Fin n → X) {G : Type} [AddCommGroup G] (f : (Fin n → X) → G) :
    (∑ j : Edge n, (f (route u y c j false) - f (route u y c j true))) = f u - f y := by
  let g := fun (x : Fin n → X) (k : ℕ) => f (blend x c (first n k))
  have h0 (x) : g x 0 = f x := by
    have he : blend x c (first n 0) = x := by funext i; simp [blend,first]
    exact congrArg f he
  have hn (x) : g x n = f c := by
    have he : blend x c (first n n) = c := by funext i; simp [blend,first]
    exact congrArg f he
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ i : Fin n, (g y (i.val+1) - g y i.val)) +
    (∑ i : Fin n, (g u i.val - g u (i.val+1))) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => g y (k+1) - g y k),
    Fin.sum_univ_eq_sum_range (fun k => g u k - g u (k+1)),
    sum_range_sub, sum_range_sub',h0,h0,hn,hn]
  abel

theorem route_valid {S : Finset (Index N n)} {u y c : Index N n}
    (hu : near S u c) (hy : near S y c) (j : Edge n) (b : Bool) :
    route u y c j b ∈ S := by
  unfold route
  split
  · exact hy _ (subset_univ _)
  · exact hu _ (subset_univ _)

def atPoint (o : Fin n → ZMod p) (e : ZMod p) (x : Fin n → ZMod p) :=
  fun i => o i + e*x i

theorem route_coords {u y c : Index N n} {u' y' c' z : Fin n → ZMod p} {e : ZMod p}
    (hu : coords p u = atPoint u' e z) (hy : coords p y = atPoint y' e z)
    (hc : coords p c = atPoint c' e z) (j : Edge n) (b : Bool) :
    coords p (route u y c j b) = atPoint (route u' y' c' j b) e z := by
  funext i
  have he : coords p (if j.1 then y else u) =
      atPoint (if j.1 then y' else u') e z := by split <;> assumption
  unfold route blend coords at *
  simp only [atPoint] at *
  split <;> split <;> first | exact congrFun hc i | exact congrFun he i

#print axioms route_sum
end Scales.Double.Transfer
