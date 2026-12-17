import DEntBin

/-!
# Assembling one record from a code for each coordinate
-/

noncomputable section
namespace Scales.Double.Records
open Finset Function Scales.Upper Real
open scoped Classical BigOperators

variable {p n H : ℕ} [Fact p.Prime] {U L δ : ℝ}
local notation "F" => ZMod p
local notation "X" => Fin (n+1) → ZMod p
local notation "Y" => Fin n → ZMod p


abbrev Plan (n p H : ℕ) := Fin (n+1) → Code n p H

def branch (i : Fin (n+1)) : Option (Ticket n p) → Finset (Node (Fin (n+1)) p)
  | none => ∅
  | some (R,_) => (R.lift (omitAxis i)).tree

def branches (c : Plan n p H) :=
  univ.biUnion fun i => univ.biUnion fun k => branch i ((c i).2 k)

def topNode (c : Plan n p H) : Node (Fin (n+1)) p :=
  ⟨univ, (c 0).1.val⟩

def agrees (U : ℝ) (c : Plan n p H) (x : X) :=
  ∀ i, Accept U i (c i) x ∧ (c i).1.val x = (topNode c).val x

def assemble (U : ℝ) (c : Plan n p H) : Record (Fin (n+1)) p where
  dom := agrees U c
  tree := insert (topNode c) (branches c)
  root := topNode c
  mem := mem_insert_self ..

def Sound (U L : ℝ) (i : Fin (n+1)) (c : Code n p H) :=
  Guard.Valid i U c.1 ∧ ∀ k R a, c.2 k = some (R,a) → R.Valid 1 L

variable {c : Plan n p H} {B : ℝ}

theorem branches_cert (hc : ∀ i, Sound U L i (c i)) :
    Certified 1 L (agrees U c) (branches c) := by
  apply Certified.join
  intro i _
  apply Certified.join
  intro k _
  cases he : (c i).2 k with
  | none =>
    simp only [branch]
    exact ⟨by simp,by simp,by simp⟩
  | some t =>
    obtain ⟨R,a⟩ := t
    exact (((hc i).2 k R a he).lift (omitAxis i)).2.mono le_rfl
      (fun x h => ((h i).1.2.1 k R a he).1)

theorem top_line (hu : 0 < U) (hc : ∀ i, Sound U L i (c i)) (i : Fin (n+1)) :
    Line (agrees U c) (topNode c) i := by
  intro x a b d e ha hb hd he hab
  obtain ⟨φ,hφ⟩ := (hc i).1.diff (proj i x)
  simp only [insert_proj] at hφ
  rw [← (ha i).2,← (hb i).2,← (hd i).2,← (he i).2,
    hφ a b (ha i).1.1 (hb i).1.1 (accept_arc hu (ha i).1 (hb i).1),
    hφ d e (hd i).1.1 (he i).1.1 (accept_arc hu (hd i).1 (he i).1),hab]

theorem top_guard (hb : exp (-B) ≤ 1/U^Guard.A0) (hc : ∀ i, Sound U L i (c i))
    (i : Fin (n+1)) :
    Guard 1 B (agrees U c) (assemble U c).tree (topNode c) i := by
  intro x hx u e l hl hq
  have ha : LocalAffine.Arc ((c i).1.K (proj i x)) ((1/U^Guard.A0)/l) e := by
    intro ξ hξ
    obtain ⟨k,R,a,he,rfl⟩ := (hx i).1.2.2 ξ hξ
    have hm : (R.lift (omitAxis i)).root ∈ (assemble U c).tree := by
      apply mem_insert_of_mem
      refine mem_biUnion.mpr ⟨i,mem_univ _, mem_biUnion.mpr ⟨k,mem_univ _,?_⟩⟩
      rw [he,branch]
      exact (R.lift (omitAxis i)).mem
    have hs : (R.lift (omitAxis i)).root.axes ⊆ (topNode c).axes.erase i := by
      intro j hj
      obtain ⟨t,_,rfl⟩ := mem_map.mp hj
      exact mem_erase.mpr ⟨Fin.succAbove_ne i t,mem_univ _⟩
    have hr := (hq _ hm hs).mono (div_le_div_of_nonneg_right hb (Nat.cast_nonneg l))
    rw [one_mul,mul_comm] at hr
    exact hr.near_val
  obtain ⟨a,d,h⟩ := (hc i).1.affine (proj i x) u e l hl ha
  simp only [insert_proj] at h
  refine ⟨a+d*u,d*e,fun j hj hj' => ?_⟩
  rw [← (hj' i).2,h j hj (hj' i).1.1]
  ring

theorem assemble_cert (hu : 0 < U) (hl : L ≤ B) (hb : exp (-B) ≤ 1/U^Guard.A0)
    (hc : ∀ i, Sound U L i (c i)) :
    Certified 1 B (assemble U c).dom (assemble U c).tree := by
  have h := (branches_cert hc).mono hl (fun _ => id)
  constructor
  · intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · intro x _ y _ he
      rw [show x = y from funext (fun i => he i (mem_univ _))]
    exact h.dep _ hf
  · intro f hf i
    rcases mem_insert.mp hf with rfl|hf
    · exact top_line hu hc i
    exact h.line _ hf i
  · intro f hf i hi
    rcases mem_insert.mp hf with rfl|hf
    · exact top_guard hb hc i
    exact (h.guard _ hf i hi).mono le_rfl (fun _ => id) (subset_insert _ _)

theorem union_card {α β : Type} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    {b : ℝ} (h : ∀ i ∈ s, ((t i).card : ℝ) ≤ b) :
    ((s.biUnion t).card : ℝ) ≤ s.card * b := by
  apply (Nat.cast_le.mpr (card_biUnion_le (s:=s) (t:=t))).trans
  rw [Nat.cast_sum]
  simpa using sum_le_sum h

theorem assemble_valid (hu : 0 < U) (hl : L ≤ B) (hl₀ : 0 ≤ L) (hb : exp (-B) ≤ 1/U^Guard.A0)
    (hs : 1+(n+1:ℝ)*(H*L) ≤ B) (hc : ∀ i, Sound U L i (c i)) :
    (assemble U c).Valid 1 B := by
  refine ⟨?_,assemble_cert hu hl hb hc⟩
  have ha : ((branches c).card:ℝ) ≤ (n+1:ℝ)*(H*L) := by
    conv_rhs => rw [← Nat.cast_succ,← Fintype.card_fin n.succ,← card_univ]
    apply union_card
    intro i _
    conv_rhs => rw [← Fintype.card_fin H,← card_univ]
    apply union_card
    intro k _
    cases he : (c i).2 k with
    | none => simpa [branch] using hl₀
    | some t =>
      obtain ⟨R,a⟩ := t
      exact (((hc i).2 k R a he).lift (omitAxis i)).1
  apply (Nat.cast_le.mpr (card_insert_le _ _)).trans
  rw [Nat.cast_add,Nat.cast_one,add_comm]
  exact (add_le_add le_rfl ha).trans hs

end Scales.Double.Records
