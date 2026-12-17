import DInitialVector

/-! All current packet keys are tasks. Reset their descriptions at any
new physical origin and step, independently of the previous tasks. -/
noncomputable section
namespace Scales.Double.Initial
open Records Transfer Transport Delete Finset Real
open scoped Classical BigOperators

variable {n p k H N : ℕ} {R : Type}
local notation "F" => ZMod p
local notation "Pt" => Fin n → F
local notation "K" => Key (Fin n) F

def root (n p : ℕ) : Key (Fin n) (ZMod p) := fun _ => none

theorem root_mem (C : Menu (Fin n) F) : root n p ∈ keys C :=
  mem_keys.mpr fun _ _ h => by cases h

theorem keys_nonempty (C : Menu (Fin n) F) : Nonempty ↥(keys C) := ⟨⟨_,root_mem C⟩⟩

structure Base (n p k H : ℕ) (R : Type) where
  D : (Fin n → ZMod p) → Finset (ZMod p)
  A : Offsets (Fin n) (ZMod p) k H
  b : ℝ
  η : ℝ
  V : Key (Fin n) (ZMod p) → (Fin n → ZMod p) → R → ZMod p
  lists : ∀ a t, Lists (values D A a t) (V a t)
  bound : 1 ≤ b

def Base.tasks (d : Base n p k H R) (C : Menu (Fin n) F) :
    Data n p k H ↥(keys C) R :=
  ⟨d.D,d.A,d.b,d.η,d.V,Subtype.val,d.lists,d.bound⟩

theorem zero_identity {J : Type} [Fintype J] (v : F) (L : ℝ)
    (N : ℕ) (f : R → F) (u : J → F) :
    IdentityAt v (exp L) (1/(N:ℝ)^4) f f u := by
  refine ⟨0,0,?_,?_,?_⟩
  · intro j
    simpa using (exp_pos L).le
  · intro j
    exact ⟨0,by simp,by simp; positivity⟩
  · ext
    simp [mv]

variable [NeZero p] [Fintype R]

theorem Base.ready (d : Base n p k H R) (C : Menu (Fin n) F) (o : Pt) (v : ℕ)
    (E : Finset (Index N n)) {L : ℝ} (h : Described d.V L)
    (hg : ∀ x ∈ E, AllGood d.D d.A d.b d.η C (physical o v x)) :
    Ready (d.tasks C) C o v E L n := by
  refine ⟨fun a => a.property,hg,?_⟩
  intro a
  obtain ⟨Q,hQ,hd⟩ := h a.val o v
  choose P hP hp he hval using hd
  refine ⟨fun x => P (coords p x),?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr (card_le_card ?_)) hQ
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact hP _
  · intro x _
    refine ⟨hp _,he _,?_⟩
    rw [hval,show (fun i => o i + (v:F)*coords p x i) = physical o v x from
      funext fun i => (physical_coords o v x i).symm]
    exact zero_identity _ _ _ _ _

#print axioms Base.ready
end Scales.Double.Initial
