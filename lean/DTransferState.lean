import DTransferRates
import DEntPull

/-!
A description shares a domain and a certified family of nodes across the
entire ordered vector. A subset of nodes is active in the numerical formula.
The integer matrix has no cost in the number of nodes, but is included when
counting distinct descriptions.
-/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Records Transport Transport.Walk
open scoped Classical BigOperators

variable {p n N : ℕ} {R T : Type}

structure Description (n p : ℕ) (R : Type) where
  dom : Domain (Fin n) p
  nodes : Finset (Node (Fin n) p)
  active : Finset (Node (Fin n) p)
  coeff : R → ↥active → ℤ

def Description.eval (d : Description n p R) (x : Fin n → ZMod p) : R → ZMod p :=
  mv d.coeff (fun f => f.val.val x)

structure Description.Valid (d : Description n p R) (v : ZMod p) (L : ℝ) (s : ℕ) : Prop where
  cert : Certified v L d.dom d.nodes
  count : (d.nodes.card:ℝ) ≤ L
  sub : d.active ⊆ d.nodes
  arity : ∀ f ∈ d.active, f.axes.card ≤ s
  rows : Rows d.coeff (exp L)

def coords (p : ℕ) (x : Index N n) : Fin n → ZMod p := fun i => ((x i).val : ZMod p)

theorem physical_coords (o : Fin n → ZMod p) (v : ZMod p) (x : Index N n) (i : Fin n) :
    physical o v x i = o i + v * coords p x i := by
  simp [physical,ordinary,coords]

/-- Problem data held fixed across subdivisions. -/
structure Data (n p k H : ℕ) (T R : Type) where
  D : (Fin n → ZMod p) → Finset (ZMod p)
  A : Delete.Offsets (Fin n) (ZMod p) k H
  b : ℝ
  η : ℝ
  V : Key (Fin n) (ZMod p) → (Fin n → ZMod p) → R → ZMod p
  w : T → Key (Fin n) (ZMod p)
  lists : ∀ a t, Lists (values D A a t) (V a t)
  bound : 1 ≤ b

variable {k H : ℕ} [NeZero p] [NeZero N] [Fintype R]

/-- The current common step is an ordinary natural number. Coordinates of
the starting block are reduced modulo p only when evaluating the fields. -/
def Task (d : Data n p k H T R) (C : Menu (Fin n) (ZMod p))
    (o : Fin n → ZMod p) (v : ℕ) (a : T) (x : Index N n) (L : ℝ) (s : ℕ)
    (f : Description n p R) : Prop :=
  f.Valid v L s ∧ f.dom (coords p x) ∧
  IdentityAt (v:ZMod p) (exp L) (1/(N:ℝ)^4)
    (d.V (d.w a) (physical o v x)) (f.eval (coords p x))
    (column d.V C (d.w a) (physical o v x))

structure Ready (d : Data n p k H T R) (C : Menu (Fin n) (ZMod p))
    (o : Fin n → ZMod p) (v : ℕ) (E : Finset (Index N n)) (L : ℝ) (s : ℕ) : Prop where
  avail : ∀ a, d.w a ∈ keys C
  good : ∀ x ∈ E, AllGood d.D d.A d.b d.η C (physical o v x)
  desc : ∀ a, ∃ r : Index N n → Description n p R,
    ((E.image r).card:ℝ) ≤ exp L ∧ ∀ x ∈ E, Task d C o v a x L s (r x)

structure Resolved (d : Data n p k H T R) (C : Menu (Fin n) (ZMod p))
    (o : Fin n → ZMod p) (v : ℕ) (E : Finset (Index N n)) (L : ℝ) : Prop where
  avail : ∀ a, d.w a ∈ keys C
  good : ∀ x ∈ E, AllGood d.D d.A d.b d.η C (physical o v x)
  finish : ∀ a, ∀ x ∈ E, IdentityAt (v:ZMod p) (exp L) (1/(N:ℝ)^4)
    (d.V (d.w a) (physical o v x)) 0 (column d.V C (d.w a) (physical o v x))

def payoff (g : (Fin n → ZMod p) → ℝ) (o : Fin n → ZMod p)
    (v : ℕ) (E : Finset (Index N n)) (penalty : ℝ) :=
  (𝔼 x : Index N n, g (physical o v x)) -
    penalty * (omitted E:ℝ) / Fintype.card (Index N n)

end Scales.Double.Transfer
