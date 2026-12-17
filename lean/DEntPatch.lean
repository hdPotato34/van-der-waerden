import DEntPatchBox

/-! Cyclic shifts in the reference subbox preserve its full law.
One bit per coordinate describes all resulting offsets. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Records Transport Transport.Walk Scales.Upper
open scoped Classical BigOperators
local notation "BBox" => Scales.Upper.Boxes.Box

variable {n p N U W : ℕ} [Fact p.Prime] [NeZero N] [NeZero U] {R : Type}
local notation "F" => ZMod p

namespace Ref

variable (C : BBox (Fin n) p)

def shift (z : Index U n) : Seed C := fun i => ((z i).val : ZMod (C.m i))

def make (N U : ℕ) (E : Domain (Fin n) p) : Patch n p N U where
  Ω := Seed C
  fin := inferInstance
  ne := inferInstance
  point z ω := sample C N (ω + shift C z)
  hit z ω := E (coords p (sample C N (ω + shift C z)))
  offset ω u i := (C.r i:F) + (C.v:F)*(((ω i).val:F) - (if u i then (C.m i:F) else 0))

omit [Fact p.Prime] [NeZero U] in
theorem shift_zero : shift C (0 : Index U n) = 0 := by
  ext i
  simp [shift]

omit [Fact p.Prime] [NeZero N] [NeZero U] in
theorem law (E : Domain (Fin n) p) (z : Index U n) (g : Index N n → ℝ) :
    (𝔼 ω, bit ((make C N U E).hit z ω)*g ((make C N U E).point z ω)) =
    𝔼 ω, bit ((make C N U E).hit 0 ω)*g ((make C N U E).point 0 ω) := by
  simp only [make,shift_zero,add_zero]
  apply Fintype.expect_equiv (Equiv.addRight (shift C z))
  exact fun _ => rfl

omit [Fact p.Prime] in
theorem wrap {e : ℕ} {hNp : N ≤ p} (hs : C.Step (whole n hNp) e)
    (hw : Sized C W) (hu : U ≤ W) (E : Domain (Fin n) p)
    (z : Index U n) (ω : Seed C) :
    ∃ u, ∀ i, coords p ((make C N U E).point z ω) i =
      (make C N U E).offset ω u i + (e:F)*coords p z i := by
  refine ⟨fun i => decide (C.m i ≤ (ω i).val + ((shift C z) i).val),?_⟩
  intro i
  have hv : C.v = e := by simpa [whole] using hs.2.1
  have hx : ((shift C z) i).val = (z i).val :=
    ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans_le (hu.trans (hw i).1))
  simp only [make,sample_coord C hs]
  simp only [Boxes.Box.point,Pi.add_apply,coords,Nat.cast_add,
    Nat.cast_mul,hv,decide_eq_true_eq]
  split
  next h =>
    rw [ZMod.val_add_of_le h,Nat.cast_sub h,Nat.cast_add,hx]
    ring
  next h =>
    rw [ZMod.val_add_of_lt (lt_of_not_ge h),Nat.cast_add,hx]
    ring

theorem valid {e v : ℕ} {hNp : N ≤ p} (hs : C.Step (whole n hNp) e)
    (hw : Sized C W) (hu : U ≤ W) (f : Description n p R) (D : Finset (Index N n))
    {β : ℝ} (hd : Dense C (fun x => region p D x ∧
      ∀ a ∈ f.nodes, Quiet ((v:F)*(e:F)*a.val x) (1/(W:ℝ)^6)) β) :
    ∃ P : Patch n p N U, P.Valid f D e v W β := by
  let E := fun x => region p D x ∧
      ∀ a ∈ f.nodes, Quiet ((v:F)*(e:F)*a.val x) (1/(W:ℝ)^6)
  refine ⟨make C N U E,?_,law C E,?_,fun z ω h => h.2,wrap C hs hw hu E⟩
  · simp only [make,shift_zero,add_zero]
    exact sample_mass C hs hd
  · intro z ω h
    obtain ⟨a,ha,he⟩ := h.1
    rw [coords_inj hNp he] at ha
    exact ha

end Ref

theorem patches {T : Type} [Fintype T] [Nonempty T] {L δ : ℝ} {s v : ℕ} :
    Patches p n N U W T R L δ s v := by
  intro f D hf hmem hd hNp hu hw hn hb hδ hδ' hret hN
  have hc (j : T) : Certified (v:F) L (Ref.region p (D j)) (f j).nodes := by
    apply (hf j).cert.mono le_rfl
    rintro _ ⟨z,hz,rfl⟩
    exact hmem j z hz
  have hl (j : T) : (f j).nodes.card ≤ ⌈L⌉₊ :=
    Nat.cast_le (α:=ℝ) |>.mp ((hf j).count.trans (Nat.le_ceil L))
  obtain ⟨e,he,he',C,hC⟩ := reference (fun _ => Ref.whole n hNp)
    (fun j => Ref.region p (D j)) (fun j => (f j).nodes) hc hl (fun _ => rfl)
    hw hn hb hδ hδ' (fun j => Ref.dense_whole hNp (D j) (hd j)) hret hN (fun _ _ => le_rfl)
  choose P hP using fun j => Ref.valid (C j) (v:=v) (hC j).1 (hC j).2.1 hu
    (f j) (D j) (hC j).2.2
  exact ⟨e,he,he',P,hP⟩

#print axioms patches

end Scales.Double.Transfer
