import DInitialBundle

/-! A single list of records supplies the entries at every translate.
Pull back to a packet key by fixing inactive coordinates, translating
the others, and multiplying by the physical step. -/
noncomputable section
namespace Scales.Double.Initial
open Records Transfer Transport Delete Finset Real
open scoped Classical BigOperators

variable {n p k H : ℕ} {J R : Type} [Fintype J] [Fintype R]
local notation "F" => ZMod p
local notation "Pt" => Fin n → F
local notation "K" => Key (Fin n) F

def Described (V : K → (Pt) → R → F) (L : ℝ) : Prop :=
  ∀ (w : K) (o : Pt) (v : F), ∃ Q : Finset (Description n p R),
    (Q.card : ℝ) ≤ exp L ∧ ∀ x : Pt, ∃ d ∈ Q, d.Valid v L n ∧ d.dom x ∧
      d.eval x = V w (fun i => o i + v*x i)

def bias (A : Offsets (Fin n) F k H) (w : K) (o : Pt) (f : Fin n → Slot k H) :=
  shifted A f (loc w o)

theorem pull_input (A : Offsets (Fin n) F k H) (w : K) (o : Pt) (v : F)
    (x : Pt) (f : Fin n → Slot k H) :
    Records.sub (free w) (bias A w o f) v x =
      shifted A f (loc w (fun i => o i + v*x i)) := by
  funext i
  cases hw : w i <;> simp [Records.sub,free,hw,bias,shifted,loc,add_right_comm]

theorem valid_bundle_pull (P : R → Record (Fin n) p) (S : Finset (Fin n))
    (o : R → Pt) (v : F) {B L : ℝ} (hp : ∀ j, (P j).Valid 1 B)
    (hb : 1 ≤ B) (hl : B ≤ L) (hL : Fintype.card R * (B+1) ≤ L) :
    (bundle fun j => (P j).pull S (o j) v).Valid v L n := by
  refine bundle_valid (B := B) ?_ ?_ (zero_le_one.trans hb) hl ?_
  · intro j
    simpa only [one_mul] using (hp j).pull S (o j) v
  · intro j
    exact (card_le_univ _).trans_eq (Fintype.card_fin n)
  · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (Nat.cast_nonneg _)).trans hL

theorem describe_vector {D : (Pt) → Finset F} {Y : (Pt) → J → F} {B L : ℝ}
    (hY : ∀ x, Lists (D x) (Y x)) (A : Offsets (Fin n) F k H) (h : Covers D B)
    (hb : 1 ≤ B) (hl : B ≤ L)
    (hL : Fintype.card (Position (Fin n) J k H) * (B+1) ≤ L) :
    Described (vector Y A) L := by
  intro w o v
  obtain ⟨Q,hq,hr,hh⟩ := padded_cover h hb
  let I := Position (Fin n) J k H
  let maker := fun P : I → Record (Fin n) p =>
    bundle fun j => (P j).pull (free w) (bias A w o j.1) v
  let T := Fintype.piFinset (fun _ : I => Q)
  refine ⟨T.image maker,?_,?_⟩
  · apply (Nat.cast_le.mpr card_image_le).trans
    rw [show T.card = Q.card ^ Fintype.card I by simp only
      [T,Fintype.card_piFinset,prod_const,card_univ],Nat.cast_pow]
    apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hq _)
    rw [← exp_nat_mul]
    exact exp_le_exp.mpr hL
  · intro x
    let t := fun i => o i + v*x i
    have he (j : I) : ∃ r ∈ Q, r.Hit (shifted A j.1 (loc w t)) (vector Y A w t j) := by
      apply hh
      unfold vector
      split
      · exact (hY _).valid _
      · exact Or.inl rfl
    choose P hP hp using he
    have hT : P ∈ T := Fintype.mem_piFinset.mpr hP
    refine ⟨_,mem_image_of_mem maker hT,?_,?_,?_⟩
    · exact valid_bundle_pull P _ (fun j => bias A w o j.1) v
        (fun j => hr _ (hP j)) hb hl hL
    · intro j
      change (P j).dom (Records.sub _ _ _ x)
      rw [pull_input]
      exact (hp j).1
    · funext j
      unfold maker
      rw [eval_bundle]
      change (P j).root.val (Records.sub _ _ _ x) = _
      rw [pull_input]
      exact (hp j).2

end Scales.Double.Initial
