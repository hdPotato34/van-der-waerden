import DEntRecord

/-!
# Pulling records back to active coordinates

Inactive coordinates are fixed at the indicated offset at every node,
including the children. The active scale may wrap modulo p.
-/

noncomputable section
namespace Scales.Double.Records
open Finset Function Scales.Upper Real
open scoped Classical BigOperators

variable {p : ℕ} {I J : Type} [DecidableEq I] [DecidableEq J]
local notation "F" => ZMod p

variable (S : Finset I) (o : I → ZMod p) (a : ZMod p)

def sub (x : I → F) (i : I) := if i ∈ S then o i + a * x i else o i

def Node.pull (f : Node I p) (S : Finset I) (o : I → F) (a : F) : Node I p :=
  ⟨f.axes ∩ S, f.val ∘ sub S o a⟩

def Record.pull (R : Record I p) (S : Finset I) (o : I → F) (a : F) : Record I p where
  dom := R.dom ∘ sub S o a
  tree := R.tree.image (fun f => f.pull S o a)
  root := R.root.pull S o a
  mem := mem_image_of_mem _ R.mem

theorem sub_update {i : I} (hi : i ∈ S) (x : I → F) (t : F) :
    sub S o a (update x i t) = update (sub S o a x) i (o i + a*t) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [sub,hi]
  simp [sub, update_of_ne hj]

variable {D : Domain I p} {v : ZMod p} {B : ℝ} {T : Finset (Node I p)}
  {f : Node I p}

theorem Depends.pull (hf : Depends D f) :
    Depends (D ∘ sub S o a) (f.pull S o a) := by
  intro x hx y hy h
  apply hf _ hx _ hy
  intro i hi
  by_cases hS : i ∈ S
  · simp [sub,hS,h i (mem_inter.mpr ⟨hi,hS⟩)]
  simp [sub,hS]

theorem Certified.pull (h : Certified v B D T) :
    Certified (v*a) B (D ∘ sub S o a) (T.image (fun g => g.pull S o a)) := by
  constructor
  · intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    exact (h.dep f hf).pull S o a
  · intro g hg i
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    by_cases hi : i ∈ S
    · intro x r s t u hr hs ht hu hrs
      simp only [Node.pull, comp_apply, sub_update S o a hi] at hr hs ht hu ⊢
      apply h.line f hf i _ _ _ _ _ hr hs ht hu
      rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← mul_sub, ← mul_sub, hrs]
    exact ((h.dep f hf).pull S o a).off_line (fun hh => hi (mem_inter.mp hh).2)
  · intro g hg i hi
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    obtain ⟨hif,hiS⟩ := mem_inter.mp hi
    intro x hx u e l hl hq
    have hchild (z : Node I p) (hz : z ∈ T) (hsub : z.axes ⊆ f.axes.erase i) :
        Quiet (v*(a*e)*z.val (sub S o a x)) (exp (-B)/l) := by
      rw [← mul_assoc v]
      apply hq (z.pull S o a) (mem_image_of_mem _ hz)
      intro j hj
      obtain ⟨hjz,hjS⟩ := mem_inter.mp hj
      obtain ⟨hne,hjf⟩ := mem_erase.mp (hsub hjz)
      exact mem_erase.mpr ⟨hne,mem_inter.mpr ⟨hjf,hjS⟩⟩
    obtain ⟨r,s,hrs⟩ := h.guard f hf i hif _ hx (o i+a*u) (a*e) l hl hchild
    refine ⟨r,s,?_⟩
    intro j hj hd
    simp only [Node.pull, comp_apply, sub_update S o a hiS,
      mul_add, ← mul_assoc, ← add_assoc] at hd ⊢
    exact hrs j hj hd

theorem Record.Valid.pull {R : Record I p} (h : R.Valid v B) :
    (R.pull S o a).Valid (v*a) B :=
  ⟨(Nat.cast_le.mpr card_image_le).trans h.1, h.2.pull S o a⟩

theorem Record.pull_hit (R : Record I p) (x : I → F) (r : F) :
    (R.pull S o a).Hit x r ↔ R.Hit (sub S o a x) r := Iff.rfl

#print axioms Record.Valid.pull

end Scales.Double.Records
