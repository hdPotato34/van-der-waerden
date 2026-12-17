import DTransferState

/-! Face evaluations formed by fixing one active axis on each edge.
The matrix below merges repeated evaluations without increasing their cost. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Records Transport
open scoped Classical BigOperators

variable {I J K G : Type} [Fintype J] [Fintype K] [AddCommGroup G]

def pickIf (x : I) (s : Finset I) (h : Prop) (j : ↥s) : ℤ :=
  if h ∧ j.val = x then 1 else 0

theorem pickIf_sum {x : I} {h : Prop} {s : Finset I} (hx : h → x ∈ s)
    (f : I → G) :
    ∑ j : ↥s, pickIf x s h j • f j.val = if h then f x else 0 := by
  by_cases hh : h
  · rw [sum_eq_single (⟨x,hx hh⟩ : ↥s)]
    · simp [pickIf,hh]
    · intro j _ hj
      have hn : j.val ≠ x := fun he => hj (Subtype.ext he)
      simp [pickIf,hn]
    · simp
  · simp [hh,pickIf]

theorem pickIf_rows {x : I} {h : Prop} {s : Finset I} (hx : h → x ∈ s) :
    ∑ j : ↥s, |(pickIf x s h j : ℝ)| ≤ 1 := by
  by_cases hh : h
  · rw [sum_eq_single (⟨x,hx hh⟩ : ↥s)]
    · simp [pickIf,hh]
    · intro j _ hj
      have hn : j.val ≠ x := fun he => hj (Subtype.ext he)
      simp [pickIf,hn]
    · simp
  · simp [hh,pickIf]

theorem rows_sub {M N : I → J → ℤ} {a b : ℝ} (h : Rows M a) (h' : Rows N b) :
    Rows (M-N) (a+b) := by
  intro i
  apply le_trans _ (add_le_add (h i) (h' i))
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => by simp only [Pi.sub_apply, Int.cast_sub]; exact abs_sub _ _

theorem rows_sum {M : K → I → J → ℤ} {a : ℝ} (h : ∀ k, Rows (M k) a) :
    Rows (∑ k, M k) (Fintype.card K * a) := by
  intro i
  simp only [Finset.sum_apply, Int.cast_sum]
  apply le_trans (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _))
  rw [sum_comm]
  simpa using sum_le_sum (s := univ) fun k _ => h k i

theorem mv_sum_sub (M N : K → I → J → ℤ) (v : J → G) (i : I) :
    mv (∑ k, (M k-N k)) v i =
      ∑ k, (mv (M k) v i - mv (N k) v i) := by
  simp only [mv,Finset.sum_apply,sum_smul,Pi.sub_apply,sub_smul]
  rw [sum_comm]
  simp only [sum_sub_distrib]

abbrev Edge (n : ℕ) := Bool × Fin n

variable {p n s : ℕ} {R : Type}

def axes (i : Fin n) : Finset (Fin n) := univ.erase i

def face (o : Edge n → Bool → (Fin n → ZMod p)) (e : ZMod p) (j : Edge n) (side : Bool)
    (f : Node (Fin n) p) := f.pull (axes j.2) (o j side) e

def faces (d : Description n p R) (o : Edge n → Bool → (Fin n → ZMod p)) (e : ZMod p) :=
  univ.biUnion fun j => univ.biUnion fun side => d.nodes.image (face o e j side)

def terminals (d : Description n p R) (o : Edge n → Bool → (Fin n → ZMod p)) (e : ZMod p) (s : ℕ) :=
  (faces d o e).filter (fun f => f.axes.card ≤ s)

theorem faces_count (d : Description n p R) (o : Edge n → Bool → (Fin n → ZMod p)) (e : ZMod p) :
    (faces d o e).card ≤ 4*n*d.nodes.card := by
  refine card_biUnion_le.trans (le_trans (sum_le_sum fun j _ =>
    card_biUnion_le.trans (sum_le_sum fun side _ => card_image_le)) ?_)
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    smul_eq_mul, Edge]
  exact le_of_eq (by ring)

variable {d : Description n p R} {o : Edge n → Bool → (Fin n → ZMod p)} {v e : ZMod p} {L L' : ℝ}

theorem face_active (h : d.Valid v L (s+1)) (f : ↥d.active) (j : Edge n)
    (side : Bool) (ha : j.2 ∈ f.val.axes) :
    face o e j side f.val ∈ terminals d o e s := by
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr
    ⟨side,mem_univ _,mem_image_of_mem _ (h.sub f.property)⟩⟩,?_⟩
  have he : (face o e j side f.val).axes = f.val.axes.erase j.2 := by
    ext i
    simp [face,Node.pull,axes,mem_erase,and_comm]
  rw [he]
  have := card_erase_lt_of_mem ha
  have := h.arity _ f.property
  omega

def faceDomain (d : Description n p R) (o : Edge n → Bool → (Fin n → ZMod p)) (e : ZMod p) : Domain (Fin n) p :=
  fun x => ∀ j side, d.dom (sub (axes j.2) (o j side) e x)

theorem faces_cert (h : d.Valid v L (s+1)) (hl : L ≤ L') :
    Certified (v*e) L' (faceDomain d o e) (faces d o e) := by
  apply Certified.join
  intro j _
  apply Certified.join
  intro side _
  exact (h.cert.pull (axes j.2) (o j side) e).mono hl (fun _ hx => hx j side)

def selectFace (d : Description n p R) (o : Edge n → Bool → (Fin n → ZMod p)) (e : ZMod p) (s : ℕ)
    (j : Edge n) (side : Bool) (f : ↥d.active) :=
  pickIf (face o e j side f.val) (terminals d o e s) (j.2 ∈ f.val.axes)

def faceMatrix (d : Description n p R) (o : Edge n → Bool → (Fin n → ZMod p)) (e : ZMod p) (s : ℕ) :=
  ∑ j, (selectFace d o e s j false - selectFace d o e s j true)

theorem face_rows (h : d.Valid v L (s+1)) :
    Rows (faceMatrix d o e s) (4*n) := by
  have hp (j : Edge n) (b : Bool) : Rows (selectFace d o e s j b) 1 :=
    fun f => pickIf_rows (face_active h f j b)
  have ht := rows_sum (fun j => rows_sub (hp j false) (hp j true))
  rw [show (4*(n:ℝ)) = Fintype.card (Edge n) * (1+1:ℝ) by
    simp [Edge]; ring]
  exact ht

#print axioms face_rows
end Scales.Double.Transfer
