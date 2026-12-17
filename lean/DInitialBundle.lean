import DTransferState

/-! Initial simultaneous descriptions of a vector of recorded entries.
The common domain is the intersection of the record domains. -/
noncomputable section
namespace Scales.Double.Initial
open Records Transfer Transport Finset Real
open scoped Classical BigOperators

variable {n p : ℕ} {R : Type} [Fintype R]
local notation "F" => ZMod p

def roots (P : R → Record (Fin n) p) := univ.image fun j => (P j).root

def pick (P : R → Record (Fin n) p) (j : R) : ↥(roots P) :=
  ⟨(P j).root, mem_image_of_mem _ (mem_univ j)⟩

def bundle (P : R → Record (Fin n) p) : Description n p R where
  dom x := ∀ j, (P j).dom x
  nodes := univ.biUnion fun j => (P j).tree
  active := roots P
  coeff j f := if f = pick P j then 1 else 0

theorem eval_bundle (P : R → Record (Fin n) p) (x : Fin n → F) (j : R) :
    (bundle P).eval x j = (P j).root.val x := by
  change (∑ f : ↥(roots P), (if f = pick P j then 1 else 0 : ℤ) • f.val.val x) = _
  rw [sum_eq_single (pick P j)]
  · simp [pick]
  · intro f _ hf
    change (if f = pick P j then 1 else 0 : ℤ) • f.val.val x = 0
    simp [hf]
  · simp

theorem bundle_valid {P : R → Record (Fin n) p} {v : F} {s : ℕ} {B L : ℝ}
    (hp : ∀ j, (P j).Valid v B) (hs : ∀ j, (P j).root.axes.card ≤ s)
    (hb : 0 ≤ B) (hl : B ≤ L) (hL : Fintype.card R * B ≤ L) :
    (bundle P).Valid v L s := by
  constructor
  · apply Certified.join
    exact fun j _ => (hp j).2.mono hl (fun _ hx => hx j)
  · apply le_trans (Nat.cast_le.mpr (card_biUnion_le (s := univ) (t := fun j => (P j).tree)))
    rw [Nat.cast_sum]
    apply le_trans (sum_le_sum fun j _ => (hp j).1)
    simpa using hL
  · intro f hf
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    exact mem_biUnion.mpr ⟨j,mem_univ _,(P j).mem⟩
  · intro f hf
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    exact hs j
  · intro j
    change (∑ f : ↥(roots P), |((if f = pick P j then 1 else 0 : ℤ) : ℝ)|) ≤ exp L
    rw [sum_eq_single (pick P j)]
    · simpa using Real.one_le_exp_iff.mpr (hb.trans hl)
    · intro f _ h
      simp [h]
    · simp

def padding (n p : ℕ) : Record (Fin n) p where
  dom _ := True
  tree := {⟨∅,0⟩}
  root := ⟨∅,0⟩
  mem := mem_singleton_self _

theorem padding_valid (v : F) {B : ℝ} (hb : 1 ≤ B) : (padding n p).Valid v B := by
  refine ⟨by simpa [padding] using hb,?_⟩
  constructor
  · intro f hf
    obtain rfl := mem_singleton.mp hf
    exact fun _ _ _ _ _ => rfl
  · intro f hf
    obtain rfl := mem_singleton.mp hf
    exact fun _ _ _ _ _ _ _ _ _ _ _ => rfl
  · intro f hf
    obtain rfl := mem_singleton.mp hf
    intro i hi
    exact (notMem_empty _ hi).elim

def Covers (D : (Fin n → F) → Finset F) (B : ℝ) : Prop :=
  ∃ Q : Finset (Record (Fin n) p), (Q.card : ℝ) ≤ exp B ∧ (∀ r ∈ Q, r.Valid 1 B) ∧
    ∀ x, ∀ ξ ∈ D x, ∃ r ∈ Q, r.Hit x ξ

theorem padded_cover {D : (Fin n → F) → Finset F} {B : ℝ}
    (h : Covers D B) (hb : 1 ≤ B) :
    ∃ Q : Finset (Record (Fin n) p), (Q.card : ℝ) ≤ exp (B+1) ∧ (∀ r ∈ Q, r.Valid 1 B) ∧
      ∀ x ξ, ξ = 0 ∨ ξ ∈ D x → ∃ r ∈ Q, r.Hit x ξ := by
  obtain ⟨Q,hq,hr,hh⟩ := h
  refine ⟨insert (padding n p) Q,?_,?_,?_⟩
  · apply (Nat.cast_le.mpr (card_insert_le _ _)).trans
    rw [Nat.cast_add,Nat.cast_one,exp_add]
    have he : 1 ≤ exp B := one_le_exp_iff.mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (exp_pos B).le]
  · intro r hr'
    rcases mem_insert.mp hr' with rfl | h'
    · exact padding_valid _ hb
    · exact hr _ h'
  · intro x ξ hξ
    rcases hξ with rfl|h'
    · exact ⟨_,mem_insert_self _ _,trivial,rfl⟩
    obtain ⟨r,hq',hr'⟩ := hh _ _ h'
    exact ⟨r,mem_insert_of_mem hq',hr'⟩

end Scales.Double.Initial
