import Boxes
import Mathlib.Algebra.BigOperators.Fin

/-! Product forms are closed under interpolation with a new anchor.
The degree reduction has d lower order terms, one for each factor,
even when the same coordinate occurs in several factors. -/

namespace Scales.Upper.Boxes
open Finset
noncomputable section

structure Form (α : Type) (p d : ℕ) where
  a : ZMod p
  axis : Fin d → α
  b : Fin d → ZMod p
  c : Fin d → ZMod p

namespace Form
variable {α : Type} {p d : ℕ}

def val (f : Form α p d) (z : α → ZMod p) : ZMod p :=
  f.a * ∏ i, (f.b i*z (f.axis i) + f.c i)

def const (a : ZMod p) : Form α p 0 :=
  ⟨a,Fin.elim0,Fin.elim0,Fin.elim0⟩

@[simp] lemma val_zero (f : Form α p 0) (z) : f.val z = f.a := by simp [val]

def insert (f : Form α p d) (s : α) (b c : ZMod p) : Form α p (d+1) :=
  ⟨f.a, Fin.cons s f.axis, Fin.cons b f.b, Fin.cons c f.c⟩

@[simp] lemma val_insert (f : Form α p d) (s : α) (b c : ZMod p) (z) :
    (f.insert s b c).val z = (b*z s+c) * f.val z := by
  simp [insert,val,Fin.prod_univ_succ]
  ring

def lead (f : Form α p d) (v : ℕ) := (v:ZMod p)^(d+1) * (f.a * ∏ i, f.b i)

def top (f : Form α p d) (B : Box α p) (z : α → ZMod p) :=
  f.a * ∏ i, (f.b i*(z (f.axis i) - B.r (f.axis i)))

def offset (f : Form α p d) (B : Box α p) (i : Fin d) :=
  f.b i * (B.r (f.axis i) : ZMod p) + f.c i

def lower (f : Form α p (d+1)) (B : Box α p) (i : Fin (d+1)) : Form α p d where
  a := f.a * f.offset B i
  axis j := f.axis (i.succAbove j)
  b j := f.b (i.succAbove j)
  c j := let k := i.succAbove j
         if k < i then f.c k else -(f.b k * (B.r (f.axis k) : ZMod p))

private lemma split (i : Fin (d+1)) (u v : Fin (d+1) → ZMod p) :
    (∏ j ∈ univ.filter (fun j => j < i), u j) * (∏ j ∈ univ.filter (fun j => i < j), v j) =
      ∏ j, if i.succAbove j < i then u (i.succAbove j) else v (i.succAbove j) := by
  rw [prod_filter, prod_filter, ← prod_mul_distrib, Fin.prod_univ_succAbove _ i]
  simp only [lt_self_iff_false, ite_false, one_mul]
  apply prod_congr rfl
  intro j _
  rcases (Fin.succAbove_ne i j).lt_or_gt with h|h
  · simp [h, h.not_gt]
  · simp [h,h.not_gt]

theorem decompose (f : Form α p (d+1)) (B : Box α p) (z : α → ZMod p) :
    f.val z = f.top B z + ∑ i, (f.lower B i).val z := by
  let u (i : Fin (d+1)) := f.b i * (z (f.axis i) - B.r (f.axis i))
  have he (i) : f.b i * z (f.axis i) + f.c i = u i + f.offset B i := by
    unfold u offset
    ring
  change f.a * (∏ i, (f.b i * z (f.axis i) + f.c i)) =
    f.a * (∏ i, u i) + _
  simp_rw [he]
  rw [prod_add_ordered univ u (f.offset B), mul_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_assoc (f.offset B i), split i, ← mul_assoc]
  unfold val
  congr 1
  apply prod_congr rfl
  intro j _
  simp only [lower,u,offset]
  split <;> ring

theorem top_point (f : Form α p d) {B : Box α p} (e v : ℕ) (hv : B.v = v*e)
    (x : α → ℕ) :
    (B.v:ZMod p) * f.top B (B.point x) =
      ((∏ i, x (f.axis i) : ℕ):ZMod p) * ((e:ZMod p)^(d+1) * f.lead v) := by
  have he (i : α) : B.point x i - B.r i = (B.v:ZMod p)*x i := by
    simp [Box.point]
  unfold top lead
  simp_rw [he, ← mul_assoc, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [Nat.cast_prod,hv,Nat.cast_mul,mul_pow]
  ring

#print axioms decompose
#print axioms top_point
end Form
end
end Scales.Upper.Boxes
