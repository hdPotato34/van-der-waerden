import Quiet
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel

/-!
# A common-domain representation of recorded functions

All values in a tree may be pulled back to the root domain. Each node
remembers its active coordinates. As guards along i we may use every
node supported on a subset of the active axes with i removed. Enlarging
the list this way weakens the hypothesis required of a record, but
preserves the induction on the number of active coordinates.
-/

noncomputable section
namespace Scales.Double.Records
open Finset Function Scales.Upper Real
open scoped Classical BigOperators

variable {p : ℕ} {I J : Type} [DecidableEq I] [DecidableEq J]
local notation "F" => ZMod p

structure Node (I : Type) (p : ℕ) where
  axes : Finset I
  val : (I → ZMod p) → ZMod p

abbrev Domain (I : Type) (p : ℕ) := (I → ZMod p) → Prop

def Depends (D : Domain I p) (f : Node I p) : Prop :=
  ∀ x, D x → ∀ y, D y → (∀ i ∈ f.axes, x i = y i) → f.val x = f.val y

def Line (D : Domain I p) (f : Node I p) (i : I) : Prop :=
  ∀ (x : I → F) (a b c d : F),
    D (update x i a) → D (update x i b) → D (update x i c) → D (update x i d) →
    a - b = c - d →
    f.val (update x i a) - f.val (update x i b) =
      f.val (update x i c) - f.val (update x i d)

def Affine (D : Domain I p) (f : Node I p) (i : I) (x : I → F) (u e : F) (l : ℕ) :=
  ∃ a b : F, ∀ j : ℕ, j < l → D (update x i (u+e*(j:F))) →
    f.val (update x i (u+e*(j:F))) = a + b*(j:F)

def Guard (v : F) (B : ℝ) (D : Domain I p) (S : Finset (Node I p))
    (f : Node I p) (i : I) : Prop :=
  ∀ (x : I → F), D x → ∀ (u e : F) (l : ℕ), 2 ≤ l →
    (∀ g ∈ S, g.axes ⊆ f.axes.erase i →
      Quiet (v*e*g.val x) (exp (-B)/l)) →
    Affine D f i x u e l

structure Certified (v : F) (B : ℝ) (D : Domain I p) (S : Finset (Node I p)) : Prop where
  dep : ∀ f ∈ S, Depends D f
  line : ∀ f ∈ S, ∀ i, Line D f i
  guard : ∀ f ∈ S, ∀ i ∈ f.axes, Guard v B D S f i

structure Record (I : Type) (p : ℕ) where
  dom : Domain I p
  tree : Finset (Node I p)
  root : Node I p
  mem : root ∈ tree

def Record.Valid (R : Record I p) (v : F) (B : ℝ) :=
  R.tree.card ≤ B ∧ Certified v B R.dom R.tree

def Record.Hit (R : Record I p) (x : I → F) (r : F) :=
  R.dom x ∧ R.root.val x = r

variable {v : ZMod p} {B B' : ℝ} {D E : Domain I p} {S T : Finset (Node I p)}
  {f : Node I p} {i : I}

omit [DecidableEq I] in
theorem Depends.restrict (hf : Depends D f) (h : ∀ x, E x → D x) : Depends E f :=
  fun x hx y hy => hf x (h x hx) y (h y hy)

theorem Line.restrict (hf : Line D f i) (h : ∀ x, E x → D x) : Line E f i :=
  fun x a b c d ha hb hc hd => hf x a b c d (h _ ha) (h _ hb) (h _ hc) (h _ hd)

theorem Guard.mono (hf : Guard v B D S f i) (hB : B ≤ B') (h : ∀ x, E x → D x)
    (hs : S ⊆ T) : Guard v B' E T f i := by
  intro x hx u e l hl hg
  obtain ⟨a,b,hab⟩ := hf x (h x hx) u e l hl (fun g hgs hsub =>
    (hg g (hs hgs) hsub).mono (div_le_div_of_nonneg_right
      (exp_le_exp.mpr (neg_le_neg hB)) (Nat.cast_nonneg _)))
  exact ⟨a,b,fun j hj h' => hab j hj (h _ h')⟩

theorem Certified.mono (hs : Certified v B D S) (hB : B ≤ B') (h : ∀ x, E x → D x) :
    Certified v B' E S :=
  ⟨fun f hf => (hs.dep f hf).restrict h,
   fun f hf i => (hs.line f hf i).restrict h,
   fun f hf i hi => (hs.guard f hf i hi).mono hB h (Subset.refl _)⟩

theorem Certified.join {ι : Type} {s : Finset ι} {trees : ι → Finset (Node I p)}
    (hs : ∀ j ∈ s, Certified v B D (trees j)) : Certified v B D (s.biUnion trees) := by
  constructor
  · intro f hf
    obtain ⟨j,hj,hf⟩ := mem_biUnion.mp hf
    exact (hs j hj).dep f hf
  · intro f hf
    obtain ⟨j,hj,hf⟩ := mem_biUnion.mp hf
    exact (hs j hj).line f hf
  · intro f hf i hi
    obtain ⟨j,hj,hf⟩ := mem_biUnion.mp hf
    exact ((hs j hj).guard f hf i hi).mono le_rfl (fun _ => id)
      (fun _ hg => mem_biUnion.mpr ⟨j,hj,hg⟩)

theorem Depends.off (hf : Depends D f) (hi : i ∉ f.axes) {x : I → F} {a : F}
    (hx : D x) (ha : D (update x i a)) :
    f.val (update x i a) = f.val x := by
  apply hf _ ha _ hx
  intro j hj
  exact update_of_ne (show j ≠ i from fun he => hi (he ▸ hj)) _ _

theorem Depends.off_line (hf : Depends D f) (hi : i ∉ f.axes) : Line D f i := by
  intro x a b c d ha hb hc hd _
  have he {s t : F} (hs : D (update x i s)) (ht : D (update x i t)) :
      f.val (update x i s) = f.val (update x i t) := by
    apply hf _ hs _ ht
    intro j hj
    have hji : j ≠ i := fun he => hi (he ▸ hj)
    simp [update_of_ne hji]
  rw [he ha hb, he hc hd, sub_self, sub_self]

end Scales.Double.Records
