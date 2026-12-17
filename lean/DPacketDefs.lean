import DPacketChance
import Mathlib.Data.Fintype.Option

/-! Packet offsets, the packets on subfaces, and the auxiliary sets in (4). -/
noncomputable section
namespace Scales.Double.Delete
open Finset Function
open scoped Classical BigOperators

abbrev Slot (k H : ℕ) := Option (Fin (H+1) × Bool × Fin k)
abbrev Triple (k H : ℕ) := Slot k H × Slot k H × Slot k H
abbrev Axis (G : Type) (k H : ℕ) := Fin (H+1) → Draw G k
abbrev Offsets (I G : Type) (k H : ℕ) := I → Axis G k H

def ell (k H : ℕ) := 1 + 2*k*(H+1)
def cost (R k : ℕ) : ℝ := R * ((k:ℝ)+1)^2

theorem card_slot (k H : ℕ) : Fintype.card (Slot k H) = ell k H := by
  simp [Slot,ell]
  ring

theorem card_triple (k H : ℕ) : Fintype.card (Triple k H) = ell k H ^ 3 := by
  simp only [Triple,Fintype.card_prod,card_slot]
  ring

variable {I G : Type} [DecidableEq I] [AddCommGroup G] [DecidableEq G]
  {k H : ℕ} {S : Finset I} {i : I}

def entry (a : Axis G k H) : Slot k H → G
  | none => 0
  | some (j,false,l) => (a j).1 l
  | some (j,true,l) => (a j).2 l

def block : Slot k H → Fin (H+1)
  | none => 0
  | some (j,_) => j

omit [DecidableEq G] in
theorem entry_update (a : Axis G k H) (d : Slot k H) {j : Fin (H+1)}
    (hj : j ≠ block d) (z : Draw G k) : entry (update a j z) d = entry a d := by
  rcases d with _ | ⟨l,_|_,r⟩
  · rfl
  all_goals simp [entry,update_of_ne (show l ≠ j from Ne.symm hj)]

def line (a : Axis G k H) (y : G) := univ.image fun j => y + entry a j

def triple (a : Axis G k H) (j : Triple k H) :=
  entry a j.1 + entry a j.2.1 - entry a j.2.2

def core (a : Axis G k H) := univ.image (triple a)

theorem card_line (a : Axis G k H) (y : G) : (line a y).card ≤ ell k H :=
  card_image_le.trans_eq ((card_univ).trans (card_slot k H))

theorem card_core (a : Axis G k H) : (core a).card ≤ ell k H ^ 3 :=
  card_image_le.trans_eq ((card_univ).trans (card_triple k H))

variable [Fintype I] (D : (I → G) → Finset G) (A : Offsets I G k H)

def choices (S : Finset I) (k H : ℕ) : Finset (I → Slot k H) :=
  Fintype.piFinset fun j => if j ∈ S then univ else {none}

theorem card_choices (S : Finset I) (k H : ℕ) :
    (choices S k H).card = ell k H ^ S.card := by
  rw [choices,Fintype.card_piFinset]
  calc
    _ = ∏ i : I, if i ∈ S then ell k H else 1 := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [hi,ell]
      ring
    _ = _ := by rw [prod_ite_mem_eq,prod_const]

theorem mem_choices {f : I → Slot k H} : f ∈ choices S k H ↔ ∀ j, j ∉ S → f j = none := by
  simp only [choices,Fintype.mem_piFinset]
  exact forall_congr' fun j => by by_cases hj : j ∈ S <;> simp [hj]

def shifted (f : I → Slot k H) (t : I → G) : I → G :=
  fun j => t j + entry (A j) (f j)

def packet (S : Finset I) (t : I → G) :=
  (choices S k H).biUnion fun f => D (shifted A f t)

def children (S : Finset I) (i : I) (t : I → G) (W : Finset G) :=
  W.biUnion fun z => packet D A (S.erase i) (update t i z)

def support (S : Finset I) (i : I) (t : I → G) (x y : G) :=
  packet D A S (update t i x) ∪ children D A S i t (line (A i) y ∪ core (A i))

def Relation (b : ℝ) (S : Finset I) (i : I) (t : I → G) (x y : G) : Prop :=
  ∀ z ∈ packet D A S (update t i (x+y)), Budget b (support D A S i t x y) z

theorem card_packet {R : ℕ} (hr : ∀ t, (D t).card ≤ R) (S : Finset I) (t : I → G) :
    (packet D A S t).card ≤ R * ell k H ^ S.card := by
  apply card_biUnion_le.trans
  apply le_trans (sum_le_sum fun f _ => hr (shifted A f t))
  simp [card_choices,mul_comm]

theorem packet_congr {B : Offsets I G k H} (he : ∀ j ∈ S, A j = B j)
    (t : I → G) : packet D A S t = packet D B S t := by
  refine biUnion_congr rfl fun f hf => ?_
  apply congrArg D
  funext j
  by_cases hj : j ∈ S
  · simp [shifted,he j hj]
  · simp [shifted,mem_choices.mp hf j hj,entry]

theorem children_congr {B : Offsets I G k H} (he : ∀ j ∈ S, A j = B j)
    (i : I) (t : I → G) (W : Finset G) :
    children D A S i t W = children D B S i t W :=
  biUnion_congr rfl fun _ _ => packet_congr D A (fun j hj => he j (mem_of_mem_erase hj)) _

theorem relation_congr {B : Offsets I G k H} (he : ∀ j ∈ S, A j = B j) (hi : i ∈ S)
    (b : ℝ) (t : I → G) (x y : G) :
    Relation D A b S i t x y ↔ Relation D B b S i t x y := by
  unfold Relation support
  rw [packet_congr D A he,packet_congr D A he,children_congr D A he,he i hi]

theorem relation_update (b : ℝ) (S : Finset I) (i : I) (t : I → G) (z x y : G) :
    Relation D A b S i (update t i z) x y ↔ Relation D A b S i t x y := by
  simp only [Relation,support,children,update_idem]

omit [DecidableEq G] [Fintype I] in
theorem shifted_update (f : I → Slot k H) (t : I → G) (i : I) (z : G) :
    shifted A f (update t i z) =
      shifted A (update f i none) (update t i (z + entry (A i) (f i))) := by
  funext j
  by_cases hj : j = i <;> simp [shifted,hj,entry]

theorem restrict_choice {f : I → Slot k H} (hf : f ∈ choices S k H) (i : I) :
    update f i none ∈ choices (S.erase i) k H := by
  apply mem_choices.mpr
  intro j hj
  by_cases he : j = i
  · simp [he]
  rw [update_of_ne he]
  exact mem_choices.mp hf j fun hin => hj (mem_erase.mpr ⟨he,hin⟩)

/-- The first equality in (4), with coincident offsets allowed. -/
theorem packet_split (hi : i ∈ S) (t : I → G) (y : G) :
    packet D A S (update t i y) = children D A S i t (line (A i) y) := by
  ext z
  constructor
  · intro hz
    obtain ⟨f,hf,hz⟩ := mem_biUnion.mp hz
    rw [shifted_update] at hz
    exact mem_biUnion.mpr ⟨_,mem_image.mpr ⟨f i,mem_univ _,rfl⟩,
      mem_biUnion.mpr ⟨_,restrict_choice hf i,hz⟩⟩
  · intro hz
    obtain ⟨a,ha,hz⟩ := mem_biUnion.mp hz
    obtain ⟨d,_,rfl⟩ := mem_image.mp ha
    obtain ⟨f,hf,hz⟩ := mem_biUnion.mp hz
    have hn : f i = none := mem_choices.mp hf i (notMem_erase _ _)
    have hc : update f i d ∈ choices S k H := by
      refine mem_choices.mpr fun j hj => ?_
      rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      exact mem_choices.mp hf j fun h => hj (mem_of_mem_erase h)
    refine mem_biUnion.mpr ⟨_,hc,?_⟩
    rw [shifted_update,update_self,update_idem,← hn,update_eq_self]
    exact hz

end Scales.Double.Delete
