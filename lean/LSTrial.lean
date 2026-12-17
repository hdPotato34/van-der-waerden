import LSCompact
import LSBandSpec
import LNSize

/-!
A test stores its level, length and word. A witnessing progression only
appears in a proposition, so repeating the word on a different progression
does not create another test. The coordinates of a letter are labels at
all levels. Equal upper coordinates specify the nested blocks.
-/
noncomputable section
namespace Scales.Convolution
open Num Finset
open scoped Classical

variable {β : ℕ → Type} (W : ∀ j, ℤ → β j) (active : ℕ → ℕ → Prop)

def bandWord (r : ℕ) (a : ℤ) (d : ℕ) (i : Fin r) (j : ℕ) : β j :=
  W j (a + (i.val:ℤ)*(d:ℤ))

structure Trial where
  u : ℕ
  r : ℕ
  w : Fin r → ∀ j, β j
  hu : 65536 ≤ u
  lo : 1/(2:ℝ)^u * K (u+3) ≤ (r:ℝ)
  hi : r ≤ K (u+3)
  witness : ∃ (a : ℤ) (d : ℕ), active u d ∧ w = bandWord W r a d
  fixed : ∀ j, u+2 ≤ j → ∀ i l, w i j = w l j

namespace Trial
variable {W active}

def ε (e : Trial W active) := 1/(2:ℝ)^e.u
def D (e : Trial W active) := 2^(2*e.u^4)

theorem pos (e : Trial W active) : 0 < e.r := by
  have hk := K_pos (e.u+3)
  exact_mod_cast (show (0:ℝ) < e.r from lt_of_lt_of_le (by positivity) e.lo)

theorem short_pos {u r : ℕ} (h : 1/(2:ℝ)^u * K (u+3) ≤ (r:ℝ)) : 0 < r := by
  have hk := K_pos (u+3)
  exact_mod_cast (show (0:ℝ) < r from lt_of_lt_of_le (by positivity) h)

def head (e : Trial W active) := e.w ⟨0,e.pos⟩

def block (e : Trial W active) : Set (∀ j, β j) := {x | ∀ j, e.u+2 ≤ j → x j = e.head j}

def cls (e : Trial W active) (x : ∀ j, β j) (j : ℕ) : Option (β j) :=
  if e.u ≤ j then some (x j) else none

theorem mem_block (e : Trial W active) (i) : e.w i ∈ e.block :=
  fun j hj => e.fixed j hj i _

theorem nested (e d : Trial W active) (hl : d.u ≤ e.u)
    (hn : ¬ Disjoint e.block d.block) : d.block ⊆ e.block := by
  obtain ⟨x,hx,hy⟩ := Set.not_disjoint_iff.mp hn
  intro y hm j hj
  have h : d.u+2 ≤ j := by omega
  exact (hm j h).trans ((hy j h).symm.trans (hx j hj))

theorem constant (e d : Trial W active) (hl : d.u+2 ≤ e.u)
    (i j : Fin d.r) : e.cls (d.w i) = e.cls (d.w j) := by
  funext v
  by_cases hv : e.u ≤ v
  · simp [cls,hv,d.fixed v (hl.trans hv) i j]
  · simp [cls,hv]

private theorem shorter {X Y : Type} {k r D : ℕ} {w : Fin k → X} {v : Fin r → Y}
    (hw : Repeats D w) (hr : r ≤ k)
    (hc : ∀ i j, v i = v j → w (i.castLE hr) = w (j.castLE hr)) : Repeats D v := by
  intro S hs
  let emb := fun i : Fin r => i.castLE hr
  have hi : Function.Injective emb := by
    intro i j he
    have h : (emb i).val = (emb j).val := congrArg (@Fin.val k) he
    exact Fin.ext h
  rw [← card_image_of_injective S hi]
  apply hw
  intro i h1 j h2
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h1
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h2
  exact hc i j (hs i hi j hj)

theorem repeats
    (h : ∀ u, 65536 ≤ u → ∀ (a : ℤ) (d : ℕ), active u d →
      Repeats (2^(2*u^4)) (fun i : Fin (K (u+3)) => W u (a + (i.val:ℤ)*(d:ℤ))))
    (e : Trial W active) : Repeats e.D (fun i => e.cls (e.w i)) := by
  obtain ⟨a,d,ha,hw⟩ := e.witness
  refine shorter (h e.u e.hu a d ha) e.hi ?_
  intro i j hij
  have he := congrFun hij e.u
  simpa only [cls,le_refl,ite_true,Option.some.injEq,hw,bandWord,Fin.val_castLE] using he

/-- Equality of the level, length and every letter determines a test. -/
theorem same (e d : Trial W active) (hl : e.u = d.u) (hr : e.r = d.r)
    (hw : ∀ i j, (i : Fin e.r).val = (j : Fin d.r).val → e.w i = d.w j) : e = d := by
  cases e
  cases d
  simp only at hl hr hw
  subst_vars
  congr 1
  exact funext fun i => hw i i rfl

theorem choose_witness (e : Trial W active) :
    ∃ z : ℤ × ℕ, e.w = bandWord W e.r z.1 z.2 := by
  obtain ⟨a,d,_,hw⟩ := e.witness
  exact ⟨(a,d),hw⟩

end Trial
end Scales.Convolution
