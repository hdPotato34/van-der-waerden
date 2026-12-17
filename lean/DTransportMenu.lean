import DPacket

/-! A menu specifies all permitted fixed values on each axis. A packet key
uses none for a free coordinate and some value for a pinned coordinate. -/

noncomputable section
namespace Scales.Double.Transport
open Finset Function Delete
open scoped Classical

abbrev Key (I G : Type) := I → Option G
abbrev Menu (I G : Type) := I → Finset G

variable {I G : Type} [DecidableEq I] [DecidableEq G] [Fintype I]
  {C C' : Menu I G} {w : Key I G} {i : I} {z : G}

def free (w : Key I G) : Finset I := univ.filter (fun j => w j = none)

def loc (w : Key I G) (t : I → G) : I → G := fun j => (w j).getD (t j)

def keys (C : Menu I G) : Finset (Key I G) :=
  Fintype.piFinset fun i => insert none ((C i).image some)

theorem card_keys (C : Menu I G) : (keys C).card = ∏ i, (1+(C i).card) := by
  rw [keys,Fintype.card_piFinset]
  apply prod_congr rfl
  intro i _
  rw [card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective _),add_comm]

theorem mem_keys : w ∈ keys C ↔ ∀ j x, w j = some x → x ∈ C j := by
  simp only [keys,Fintype.mem_piFinset]
  apply forall_congr'
  intro j
  cases w j <;> simp

theorem keys_mono (h : ∀ i, C i ⊆ C' i) : keys C ⊆ keys C' := by
  intro w hw
  exact mem_keys.mpr fun j x hx => h j (mem_keys.mp hw j x hx)

theorem pin_key (h : w ∈ keys C) (hz : z ∈ C i) :
    update w i (some z) ∈ keys C := by
  apply mem_keys.mpr
  intro j x hx
  by_cases he : j = i
  · subst j
    simp only [update_self,Option.some.injEq] at hx
    rwa [← hx]
  · exact mem_keys.mp h j x (by rwa [update_of_ne he] at hx)

theorem unpin_key (h : w ∈ keys C') (hc : ∀ j, j ≠ i → C' j ⊆ C j) :
    update w i none ∈ keys C := by
  apply mem_keys.mpr
  intro j x hx
  by_cases he : j = i
  · simp [he] at hx
  · exact hc j he (mem_keys.mp h j x (by rwa [update_of_ne he] at hx))

omit [DecidableEq G] [DecidableEq I] in
@[simp] theorem mem_free : i ∈ free w ↔ w i = none := by simp [free]

omit [DecidableEq G] in
theorem free_pin (w : Key I G) (i : I) (z : G) :
    free (update w i (some z)) = (free w).erase i := by
  ext j
  by_cases he : j = i <;> simp [he,mem_erase]

omit [Fintype I] [DecidableEq G] in
theorem loc_pin (w : Key I G) (t : I → G) (i : I) (z : G) :
    loc (update w i (some z)) t = update (loc w t) i z := by
  funext j
  by_cases he : j = i <;> simp [loc,he]

variable [AddCommGroup G] {k H : ℕ}

omit [DecidableEq G] in
theorem loc_move (w : Key I G) (t : I → G) (i : I) (h : G) (hi : i ∈ free w) :
    loc w (move t i h) = move (loc w t) i h := by
  funext j
  by_cases he : j = i <;> simp [loc,move,he,mem_free.mp hi]

omit [DecidableEq G] in
theorem loc_stay (w : Key I G) (t : I → G) (i : I) (h : G) (hi : i ∉ free w) :
    loc w (move t i h) = loc w t := by
  funext j
  by_cases he : j = i
  · subst j
    cases hh : w i <;> simp_all [loc]
  · simp [loc,move,he]

def values (D : (I → G) → Finset G) (A : Offsets I G k H) (w : Key I G) (t : I → G) :=
  packet D A (free w) (loc w t)

def AllGood [Fintype G] (D : (I → G) → Finset G) (A : Offsets I G k H)
    (b η : ℝ) (C : Menu I G) (t : I → G) : Prop :=
  ∀ w ∈ keys C, Good D A b η (free w) (loc w t)

end Scales.Double.Transport
