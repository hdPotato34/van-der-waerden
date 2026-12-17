import DEntAssemble

/-! Counting axis codes and showing the finite list covers every
pair for which all guard values are available. -/

noncomputable section
namespace Scales.Double.Records
open Finset Function Scales.Upper Real
open scoped Classical BigOperators

variable {p n H : ℕ} [Fact p.Prime] {U L δ : ℝ}
local notation "F" => ZMod p
local notation "X" => Fin (n+1) → ZMod p
local notation "Y" => Fin n → ZMod p


abbrev Shelf (n p : ℕ) := Finset (Record (Fin n) p)
abbrev Books (n p : ℕ) := Guard.Piece n p → Shelf n p

def tickets (U : ℝ) (R : Shelf n p) : Finset (Option (Ticket n p)) :=
  insert none ((R ×ˢ range ⌈U^Guard.A0⌉₊).image some)

def codes (H : ℕ) (U : ℝ) (T : Finset (Guard.Piece n p)) (R : Books n p) :
    Finset (Code n p H) :=
  T.biUnion fun P => (Fintype.piFinset fun _ : Fin H => tickets U (R P)).image
    (fun w => (P,w))

def plans (H : ℕ) (U : ℝ) (T : Fin (n+1) → Finset (Guard.Piece n p))
    (R : Fin (n+1) → Books n p) :=
  Fintype.piFinset fun i => codes H U (T i) (R i)

def codeSize (U L : ℝ) (H : ℕ) :=
  U^(Guard.A0+2) * (1 + exp L * ⌈U^Guard.A0⌉₊)^H

variable {T : Finset (Guard.Piece n p)} {R : Books n p} {i : Fin (n+1)}
  {x : Fin (n+1) → ZMod p} {P : Guard.Piece n p}

omit [Fact p.Prime] in
theorem mem_codes {w : Fin H → Option (Ticket n p)} :
    (P,w) ∈ codes H U T R ↔ P ∈ T ∧ ∀ k, w k ∈ tickets U (R P) := by
  simp [codes,Fintype.mem_piFinset]

omit [Fact p.Prime] in
theorem codes_card (ht : (T.card:ℝ) ≤ U^(Guard.A0+2))
    (hr : ∀ P ∈ T, ((R P).card : ℝ) ≤ exp L) :
    ((codes H U T R).card:ℝ) ≤ codeSize U L H := by
  unfold codeSize
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity))
  apply union_card
  intro P hP
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  unfold tickets
  apply (Nat.cast_le.mpr (card_insert_le _ _)).trans
  rw [Nat.cast_add,Nat.cast_one,add_comm]
  apply add_le_add le_rfl
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [card_product,card_range,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (hr P hP) (Nat.cast_nonneg _)

theorem codes_sound (ht : ∀ P ∈ T, Guard.Valid i U P)
    (hr : ∀ P ∈ T, ∀ A ∈ R P, A.Valid 1 L) {c : Code n p H}
    (hc : c ∈ codes H U T R) : Sound U L i c := by
  obtain ⟨P,w⟩ := c
  obtain ⟨hp,hw⟩ := mem_codes.mp hc
  refine ⟨ht _ hp,fun k A a h => ?_⟩
  have h' := hw k
  change w k = some (A,a) at h
  rw [h] at h'
  simp [tickets] at h'
  exact hr P hp _ h'.1

theorem codes_cover (hu : 0 < U) (hp : P ∈ T) (hx : x ∈ P.dom)
    (hk : (P.K (proj i x)).card ≤ H)
    (hr : ∀ ξ ∈ P.K (proj i x), ∃ A ∈ R P, A.Hit (proj i x) ξ) :
    ∃ c ∈ codes H U T R, Accept U i c x ∧ c.1 = P := by
  let S := P.K (proj i x)
  let e : ↥S ↪ Fin H := (Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin H) by simpa [S] using hk)).some
  choose A ha hv using fun ξ : ↥S => hr ξ ξ.property
  let t (ξ : ↥S) := bin (U^Guard.A0) ((A ξ).root.val (proj i x)*x i)
  let w := Function.extend e (fun ξ => some (A ξ,t ξ)) (fun _ => none)
  have hw (ξ : ↥S) : w (e ξ) = some (A ξ,t ξ) := e.injective.extend_apply _ _ _
  have hn (k : Fin H) (h : k ∉ Set.range e) : w k = none := Function.extend_apply' _ _ _ h
  refine ⟨(P,w),mem_codes.mpr ⟨hp,?_⟩,⟨hx,?_,?_⟩,rfl⟩
  · intro k
    by_cases he : k ∈ Set.range e
    · obtain ⟨ξ,rfl⟩ := he
      rw [hw]
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_product.mpr
        ⟨ha ξ,mem_range.mpr (bin_lt (pow_pos hu _) _)⟩))
    rw [hn _ he]
    exact mem_insert_self ..
  · intro k B a h
    change w k = some (B,a) at h
    by_cases he : k ∈ Set.range e
    · obtain ⟨ξ,rfl⟩ := he
      rw [hw] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨(hv ξ).1,rfl⟩
    rw [hn _ he] at h
    contradiction
  · intro ξ hξ
    let y : ↥S := ⟨ξ,hξ⟩
    exact ⟨e y,A y,t y,hw y,(hv y).2⟩

end Scales.Double.Records
