import DPacketDefs

/-! The single independent block used to represent an offset in a packet. -/
noncomputable section
namespace Scales.Double.Delete
open Finset Function
open scoped Classical BigOperators

variable {I G : Type} [DecidableEq I] [AddCommGroup G] [DecidableEq G]
  {k H R : ℕ} {S : Finset I} {i : I} {D : (I → G) → Finset G}

def reflect (d : G) : Equiv.Perm (Draw G k) where
  toFun z := (fun l => d - z.1 l,z.2)
  invFun z := (fun l => d - z.1 l,z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

def testGrid (i : I) (t : I → G) (x y d : G) (z : Draw G k) :=
  pinned i t (-x) (y+d) (reflect d z)

def Pass (D : (I → G) → Finset G) (i : I) (t : I → G) (x y d : G) (z : Draw G k) :=
  ¬ Failed D (testGrid i t x y d z) (0,0)

theorem miss_pass [Fintype G] (h : Stable D k) (i : I) (t : I → G) (x y d : G)
    (ht : t i = x+y+d) :
    miss (Pass D i t x y d (k := k)) ≤ 1/2 := by
  let P := fun z : Draw G k => ¬ Failed D (pinned i t (-x) (y+d) z) (0,0)
  rw [miss_perm (P := Pass D i t x y d (k := k)) (Q := P) (reflect d) (fun _ => Iff.rfl),miss_card]
  simp only [P,not_not]
  have hh := h i t (-x) (y+d) (by rw [ht]; abel)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast hh

omit [DecidableEq I] [AddCommGroup G] in
theorem others_card (hr : ∀ t, (D t).card ≤ R) (g : Cell k → I → G) (c : Cell k) :
    ((others D g c).card : ℝ) ≤ cost R k := by
  have h : (others D g c).card ≤ R * (k+1)^2 := by
    apply card_biUnion_le.trans
    apply le_trans (sum_le_sum fun b _ => hr (g b))
    apply le_trans (sum_le_sum_of_subset (erase_subset c univ))
    simp [Cell]
    exact le_of_eq (by ring)
  unfold cost
  exact_mod_cast h

variable [Fintype I] (A : Offsets I G k H) (t : I → G) (x y : G)
  {f : I → Slot k H}

theorem support_child (hf : f ∈ choices S k H) (hi : i ∈ S) {z : G}
    (hz : z ∈ line (A i) x ∨ z ∈ line (A i) y ∪ core (A i)) :
    D (update (shifted A f (update t i (x+y))) i z) ⊆ support D A S i t x y := by
  have he : update (shifted A f (update t i (x+y))) i z =
      shifted A (update f i none) (update t i z) := by
    funext j
    by_cases hj : j = i <;> simp [shifted,hj,entry]
  rw [he,support,packet_split D A hi]
  intro a ha
  have hm : a ∈ packet D A (S.erase i) (update t i z) :=
    mem_biUnion.mpr ⟨_,restrict_choice hf i,ha⟩
  refine mem_union.mpr (hz.imp (fun h => mem_biUnion.mpr ⟨z,h,hm⟩)
    (fun h => mem_biUnion.mpr ⟨z,h,hm⟩))

/-- The top row, left column, and interior are exactly the three types of
support in (5). The argument uses positions even if some frequencies coincide. -/
theorem others_subset (hf : f ∈ choices S k H) (hi : i ∈ S) (j : Fin (H+1)) :
    others D (testGrid i (shifted A f (update t i (x+y))) x y (entry (A i) (f i))
      (A i j)) (0,0) ⊆ support D A S i t x y := by
  intro a ha
  obtain ⟨⟨l,r⟩,hc,ha⟩ := mem_biUnion.mp ha
  apply support_child A t x y hf hi _ ha
  cases l using Fin.cases <;> cases r using Fin.cases
  · simp at hc
  · rename_i r
    refine Or.inr (mem_union.mpr (Or.inl (mem_image.mpr
      ⟨some (j,false,r),mem_univ _,?_⟩)))
    simp [entry,reflect]
    abel
  · rename_i l
    refine Or.inl (mem_image.mpr ⟨some (j,true,l),mem_univ _,?_⟩)
    simp [entry,reflect,add_comm]
  · rename_i l r
    refine Or.inr (mem_union.mpr (Or.inr (mem_image.mpr
      ⟨(some (j,true,l),some (j,false,r),f i),mem_univ _,?_⟩)))
    simp [triple,entry,reflect]
    abel

theorem pass_budget (hr : ∀ t, (D t).card ≤ R) (hf : f ∈ choices S k H)
    (hi : i ∈ S) {j : Fin (H+1)}
    (hp : Pass D i (shifted A f (update t i (x+y))) x y (entry (A i) (f i)) (A i j)) :
    ∀ a ∈ D (shifted A f (update t i (x+y))),
      Budget (cost R k) (support D A S i t x y) a := by
  let u := shifted A f (update t i (x+y))
  let g := testGrid i u x y (entry (A i) (f i)) (A i j)
  have he : g (0,0) = u := by
    have hu : y + entry (A i) (f i) - -x = u i := by simp [u,shifted]; abel
    simp [g,testGrid,pinned,grid,hu]
  intro a ha
  have hs : SignedSpan (others D g (0,0)) a :=
    by_contra fun hn => hp ⟨a,by change a ∈ D (g (0,0)); rwa [he],hn⟩
  exact (hs.budget.weaken (others_card hr _ _)).mono (others_subset A t x y hf hi j)

end Scales.Double.Delete
