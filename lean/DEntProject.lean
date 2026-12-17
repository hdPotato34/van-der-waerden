import DEntPull

/-!
# Lifting a record to a larger set of axes
-/

noncomputable section
namespace Scales.Double.Records
open Finset Function Scales.Upper Real
open scoped Classical BigOperators

variable {p : ℕ} {I J : Type} [DecidableEq I] [DecidableEq J]
local notation "F" => ZMod p

variable (e : I ↪ J)

def Node.lift (f : Node I p) (e : I ↪ J) : Node J p :=
  ⟨f.axes.map e, fun x => f.val (x ∘ e)⟩

def Record.lift (R : Record I p) (e : I ↪ J) : Record J p where
  dom := fun x => R.dom (x ∘ e)
  tree := R.tree.image (fun f => f.lift e)
  root := R.root.lift e
  mem := mem_image_of_mem _ R.mem

theorem project_update (x : J → F) (i : I) (a : F) :
    update x (e i) a ∘ e = update (x ∘ e) i a := by
  funext j
  by_cases he : j = i
  · simp [he]
  simp [update_of_ne he,update_of_ne (e.injective.ne he)]

variable {R : Record I p} {v : ZMod p} {B : ℝ} {D : Domain I p}
  {S : Finset (Node I p)} {f : Node I p}

omit [DecidableEq I] [DecidableEq J] in
theorem Depends.lift (h : Depends D f) :
    Depends (fun x => D (x ∘ e)) (f.lift e) := by
  intro x hx y hy he
  exact h _ hx _ hy (fun i hi => he (e i) (mem_map.mpr ⟨i,hi,rfl⟩))

theorem Certified.lift (h : Certified v B D S) :
    Certified v B (fun x => D (x ∘ e)) (S.image fun f => f.lift e) := by
  constructor
  · intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    exact (h.dep f hf).lift e
  · intro g hg i
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    by_cases hi : i ∈ (f.lift e).axes
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      intro x a b c d ha hb hc hd he
      simp only [Node.lift,project_update] at ha hb hc hd ⊢
      exact h.line f hf j _ _ _ _ _ ha hb hc hd he
    exact ((h.dep f hf).lift e).off_line hi
  · intro g hg i hi
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    intro x hx u z l hl hq
    have hs (r : Node I p) (hr : r ∈ S) (ha : r.axes ⊆ f.axes.erase j) :
        Quiet (v*z*r.val (x ∘ e)) (exp (-B)/l) := by
      apply hq (r.lift e) (mem_image_of_mem _ hr)
      intro t ht
      obtain ⟨k,hk,rfl⟩ := mem_map.mp ht
      obtain ⟨hne,hkf⟩ := mem_erase.mp (ha hk)
      exact mem_erase.mpr ⟨e.injective.ne hne,mem_map.mpr ⟨k,hkf,rfl⟩⟩
    obtain ⟨a,b,hab⟩ := h.guard f hf j hj _ hx u z l hl hs
    refine ⟨a,b,fun k hk hk' => ?_⟩
    simp only [Node.lift,project_update] at hk' ⊢
    exact hab k hk hk'

theorem Record.Valid.lift (h : R.Valid v B) : (R.lift e).Valid v B :=
  ⟨(Nat.cast_le.mpr card_image_le).trans h.1, h.2.lift e⟩

end Scales.Double.Records
