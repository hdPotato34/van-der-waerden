import Blocks
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! Ordinary boxes in a cyclic group. Steps and starts are computed
in the natural numbers before casting, so that refinements never wrap. -/

namespace Scales.Upper.Boxes

structure Box (α : Type) (p : ℕ) where
  r : α → ℕ
  v : ℕ
  m : α → ℕ
  hv : 0 < v
  hm : ∀ i, 0 < m i
  bound : ∀ i j, j < m i → r i + v*j < p

variable {α : Type} {p e w : ℕ}

namespace Box

variable (B : Box α p)

def point (x : α → ℕ) : α → ZMod p := fun i => ((B.r i + B.v*x i : ℕ) : ZMod p)

def carrier : Set (α → ZMod p) :=
  {z | ∀ i, ∃ j < B.m i, z i = ((B.r i + B.v*j : ℕ) : ZMod p)}

theorem mem_carrier {z : α → ZMod p} :
    z ∈ B.carrier ↔ ∃ x : α → ℕ, (∀ i, x i < B.m i) ∧ z = B.point x := by
  constructor
  · intro hz
    choose x hx he using (show ∀ i, ∃ j < B.m i, z i = ((B.r i + B.v*j : ℕ) : ZMod p) from hz)
    exact ⟨x,hx,funext he⟩
  · rintro ⟨x,hx,rfl⟩ i
    exact ⟨x i,hx i,rfl⟩

theorem point_mem {x : α → ℕ} (h : ∀ i, x i < B.m i) : B.point x ∈ B.carrier :=
  B.mem_carrier.mpr ⟨x,h,rfl⟩

theorem injective_coord [NeZero p] (i : α) {x y : ℕ} (hx : x < B.m i) (hy : y < B.m i)
    (h : ((B.r i + B.v*x : ℕ) : ZMod p) = ((B.r i + B.v*y : ℕ) : ZMod p)) : x = y := by
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (B.bound i _ hx), ZMod.val_natCast_of_lt (B.bound i _ hy)] at he
  exact Nat.eq_of_mul_eq_mul_left B.hv (Nat.add_left_cancel he)

theorem injective_point [NeZero p] {x y : α → ℕ} (hx : ∀ i, x i < B.m i)
    (hy : ∀ i, y i < B.m i) (h : B.point x = B.point y) : x = y :=
  funext fun i => B.injective_coord i (hx i) (hy i) (congrFun h i)

def Step (C B : Box α p) (e : ℕ) : Prop :=
  0 < e ∧ C.v = B.v*e ∧ ∃ d : α → ℕ, ∀ i, C.r i = B.r i + B.v*d i ∧
    ∀ j < C.m i, d i + e*j < B.m i

def Subbox (C B : Box α p) : Prop := ∃ e, C.Step B e

theorem step_refl : B.Step B 1 :=
  ⟨by decide, by simp, fun _ => 0, fun _ => by simp⟩

theorem subbox_refl : B.Subbox B := ⟨1, B.step_refl⟩

variable {B} {C D : Box α p}

theorem Step.trans {f : ℕ} (h : D.Step C f) (g : C.Step B e) : D.Step B (e*f) := by
  obtain ⟨hf,hf',a,ha⟩ := h
  obtain ⟨he,he',b,hb⟩ := g
  refine ⟨Nat.mul_pos he hf, by rw [hf',he',mul_assoc], fun i => b i + e*a i, fun i => ?_⟩
  constructor
  · rw [(ha i).1, (hb i).1, he']
    ring
  · intro j hj
    rw [add_assoc, mul_assoc, ← mul_add]
    exact (hb i).2 _ ((ha i).2 j hj)

theorem Subbox.trans (h : D.Subbox C) (g : C.Subbox B) : D.Subbox B := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,g⟩ := g
  exact ⟨_,h.trans g⟩

theorem Subbox.subset (h : C.Subbox B) : C.carrier ⊆ B.carrier := by
  obtain ⟨e,_,hv,d,hd⟩ := h
  intro z hz i
  obtain ⟨j,hj,he⟩ := hz i
  refine ⟨d i + e*j,(hd i).2 _ hj,?_⟩
  rw [he, (hd i).1, hv, mul_add, ← mul_assoc, ← add_assoc]

end Box

structure Partition (B : Box α p) where
  I : Type
  fin : Fintype I
  child : I → Box α p
  sub : ∀ i, (child i).Subbox B
  cover : ∀ z ∈ B.carrier, ∃! i, z ∈ (child i).carrier

attribute [instance] Partition.fin

namespace Partition

variable {B : Box α p}

def single (B : Box α p) : Partition B where
  I := Unit
  fin := inferInstance
  child := fun _ => B
  sub := fun _ => B.subbox_refl
  cover := fun _ hz => ⟨(),hz,fun _ _ => rfl⟩

theorem unique (P : Partition B) {i j : P.I} {z : α → ZMod p}
    (hi : z ∈ (P.child i).carrier) (hj : z ∈ (P.child j).carrier) : i = j :=
  (P.cover z ((P.sub i).subset hi)).unique hi hj

noncomputable def bind (P : Partition B) (Q : ∀ i, Partition (P.child i)) : Partition B where
  I := Σ i, (Q i).I
  fin := by classical exact inferInstance
  child := fun z => (Q z.1).child z.2
  sub := fun z => ((Q z.1).sub z.2).trans (P.sub z.1)
  cover := by
    intro z hz
    obtain ⟨i,hi,_⟩ := P.cover _ hz
    obtain ⟨j,hj,_⟩ := (Q i).cover _ hi
    refine ⟨⟨i,j⟩,hj,?_⟩
    rintro ⟨a,b⟩ hab
    have he : a = i := P.unique (((Q a).sub b).subset hab) hi
    subst a
    have he' : b = j := (Q i).unique hab hj
    rw [he']

@[simp] theorem bind_child (P : Partition B) (Q : ∀ i, Partition (P.child i))
    (i : P.I) (j : (Q i).I) : (P.bind Q).child ⟨i,j⟩ = (Q i).child j := rfl

end Partition

namespace Box

theorem cut [Fintype α] [NeZero p] (B : Box α p)
    (he : 0 < e) (hw : 0 < w) (h : ∀ i, e*w ≤ B.m i) :
    ∃ P : Partition B, ∀ a, (P.child a).Step B e ∧
      ∀ i, w ≤ (P.child a).m i ∧ (P.child a).m i < 2*w := by
  classical
  let F := fun i => Classical.choice (Blocks.exists_cover he hw (h i))
  let I := ∀ i, Fin (F i).N
  let C := fun a : I => (⟨fun i => B.r i + B.v*(F i).start (a i), B.v*e,
    fun i => (F i).len (a i), Nat.mul_pos B.hv he, fun i => hw.trans_le ((F i).lo _), by
      intro i j hj
      rw [add_assoc, mul_assoc, ← mul_add]
      exact B.bound i _ ((F i).fit _ j hj)⟩ : Box α p)
  have step (a : I) : (C a).Step B e :=
    ⟨he,rfl,fun i => (F i).start (a i),fun i => ⟨rfl,(F i).fit _⟩⟩
  have mem (z : α → ZMod p) (a : I) : z ∈ (C a).carrier ↔
      ∀ i, ∃ j < (F i).len (a i),
        z i = ((B.r i + B.v*((F i).start (a i)+e*j) : ℕ) : ZMod p) := by
    simp only [carrier, Set.mem_ofPred_eq, C, mul_add, mul_assoc, add_assoc]
  have cover : ∀ z ∈ B.carrier, ∃! a, z ∈ (C a).carrier := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := B.mem_carrier.mp hz
    choose a j hj heq using (fun i => (F i).cover _ (hx i))
    refine ⟨a,(mem _ _).mpr (fun i => ⟨j i,hj i,?_⟩),?_⟩
    · unfold point
      rw [heq i]
    · intro b hb
      funext i
      obtain ⟨t,ht,ht'⟩ := (mem _ _).mp hb i
      have he' := B.injective_coord i (hx i) ((F i).fit _ _ ht) ht'
      exact ((F i).unique _ _ _ _ ht (hj i) (he'.symm.trans (heq i))).1
  exact ⟨⟨I,inferInstance,C,fun a => ⟨e,step a⟩,cover⟩,
    fun a => ⟨step a,fun i => ⟨(F i).lo _,(F i).hi _⟩⟩⟩

end Box

#print axioms Box.cut
#print axioms Box.Subbox.trans
#print axioms Partition.bind

end Scales.Upper.Boxes
