import DPacketMove

/-!
# Packet transport along one move
Packet lemmas from papers/upper/packets.tex. The good points are fixed before
sampling the bridge. All failures are measured by exact uniform averages.
-/
noncomputable section
namespace Scales.Double.Delete
open Finset Function
open scoped Classical BigOperators

variable {I G : Type} [DecidableEq I] [AddCommGroup G] [DecidableEq G]
  [Fintype I] [Fintype G] {k H : ℕ} {D : (I → G) → Finset G} {A : Offsets I G k H}
  {S : Finset I} {i : I} {t : I → G} {h : G} {b η : ℝ}

theorem miss_comp {X : Type} [Fintype X] (e : Equiv.Perm X) {P : X → Prop}
    (hp : miss P ≤ η) : miss (fun x => P (e x)) ≤ η :=
  le_trans (le_of_eq (miss_perm (Q := P) e (fun _ => Iff.rfl))) hp

/-- Equation (9) simultaneously in both directions, retaining the smaller
directional lists. Use Both.common for precisely the union in (8). -/
theorem both_bound (ht : Good D A b η S t) (hu : Good D A b η S (move t i h))
    (hi : i ∈ S) (hb : 1 ≤ b) :
    miss (Both D A b S i t h) ≤ 4/100 := by
  have hp := ht.at_axis hi
  have hq := hu.at_axis hi
  have hm := miss_and_le (miss_and_le hp.1 hp.2.1)
    (miss_comp (Equiv.subRight h) (miss_and_le hq.1 hq.2.1))
  refine le_trans ?_ (hm.trans_eq (by norm_num))
  exact miss_mono fun r h => both_of_tests hb h.1.1 h.1.2 h.2.1 h.2.2

def ChildrenGood (D : (I → G) → Finset G) (A : Offsets I G k H) (b η : ℝ)
    (S : Finset I) (i : I) (t : I → G) (h r : G) : Prop :=
  ∀ x ∈ bridges (A i) h r, Good D A b η (S.erase i) (update t i x)

theorem children_bound (ht : Good D A b η S t) (hi : i ∈ S) (h : G) :
    miss (ChildrenGood D A b η S i t h) ≤ 4*η := by
  have hp := ht.random hi
  have hm := miss_and_le (miss_and_le hp (miss_comp (Equiv.subLeft h) hp))
    (miss_and_le (miss_comp (Equiv.subRight h) hp) (miss_comp (Equiv.neg G) hp))
  refine le_trans ?_ (hm.trans_eq (by ring))
  refine miss_mono fun r hh x hx => ?_
  simp only [bridges,pair,mem_union] at hx
  rcases hx with ((hx | hx) | hx) | ((hx | hx) | hx)
  · exact hh.1.1 x hx
  · exact hh.1.2 x hx
  · exact ht.fixed hi hx
  · exact hh.2.1 x hx
  · exact hh.2.2 x hx
  · exact ht.fixed hi hx

/-- Equation (10) at an arbitrary family of points fixed before sampling. -/
theorem simultaneous_children {J : Type} [Fintype J] (u : J → I → G)
    (hu : ∀ j, Good D A b η S (u j)) (hi : i ∈ S) (h : G) :
    miss (fun r => ∀ j, ChildrenGood D A b η S i (u j) h r) ≤
      4 * Fintype.card J * η :=
  (miss_all _ (fun j => children_bound (hu j) hi h)).trans_eq (by ring)

theorem miss_iid {X : Type} [Fintype X] [Nonempty X] {P : X → Prop} {a : ℝ}
    (ha : 0 ≤ a) (hp : miss P ≤ a) (q : ℕ) :
    miss (fun r : Fin q → X => ∃ j, P (r j)) ≤ a^q := by
  have hm := miss_trials (univ : Finset (Fin q)) (fun j r => P (r j)) ha
    (fun j _ r => by simpa only [update_self] using hp)
    (fun j _ l _ h r x => by rw [update_of_ne h])
  simpa using hm

theorem miss_each {X : Type} [Fintype X] [Nonempty X] {P : X → Prop} {a : ℝ}
    (hp : miss P ≤ a) (q : ℕ) :
    miss (fun r : Fin q → X => ∀ j, P (r j)) ≤ q*a := by
  conv => rhs; rw [← Fintype.card_fin q]
  refine miss_all _ fun j => ?_
  rw [miss_resample j]
  simp only [update_self,Fintype.expect_const]
  exact hp

/-- Independent candidate bridges. The child test is simultaneous for
every candidate and every prescribed good point. -/
theorem candidates {J : Type} [Fintype J] (u : J → I → G)
    (hu : ∀ j, Good D A b η S (u j))
    (ht : Good D A b η S t) (hv : Good D A b η S (move t i h))
    (hi : i ∈ S) (hb : 1 ≤ b) (q : ℕ) :
    miss (fun r : Fin q → G => (∃ j, Both D A b S i t h (r j)) ∧
      ∀ j l, ChildrenGood D A b η S i (u l) h (r j)) ≤
      (4/100)^q + 4*q*Fintype.card J*η :=
  (miss_and_le (miss_iid (by norm_num) (both_bound ht hv hi hb) q)
    (miss_each (simultaneous_children u hu hi h) q)).trans_eq (by ring)

#print axioms both_bound
#print axioms Both.common
#print axioms simultaneous_children
#print axioms candidates

end Scales.Double.Delete
