import DEntDeck
import DGuardPeel

/-! Projecting away an axis preserves exceptional proportions.
Each of the peeled pieces has one recursively prepared guard family. -/

noncomputable section
namespace Scales.Double.Records
open Finset Function Scales.Upper Real
open scoped Classical BigOperators

variable {p n H : ℕ} [Fact p.Prime] {U L δ : ℝ}
local notation "F" => ZMod p
local notation "X" => Fin (n+1) → ZMod p
local notation "Y" => Fin n → ZMod p

open Admissible

def cylinder (i : Fin (n+1)) (E : Finset (Fin n → F)) :=
  ((univ : Finset F) ×ˢ E).image (fun z => (i.insertNth z.1 z.2 : Fin (n+1) → F))

theorem cylinder_mem (i : Fin (n+1)) {E : Finset (Fin n → F)} {x : X}
    (h : proj i x ∈ E) : x ∈ cylinder i E := by
  refine mem_image.mpr ⟨(x i,proj i x),mem_product.mpr ⟨mem_univ _,h⟩,?_⟩
  exact (insert_proj i x (x i)).trans (update_eq_self i x)

theorem cylinder_card (i : Fin (n+1)) {E : Finset (Fin n → F)}
    (h : (E.card:ℝ) ≤ δ * (p:ℝ)^n) :
    ((cylinder i E).card:ℝ) ≤ δ * (p:ℝ)^(n+1) := by
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [card_product,card_univ,ZMod.card,Nat.cast_mul,pow_succ,← mul_assoc,mul_comm]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

def loss (U D : ℝ) := 1/(2*U) + U^(Guard.A0+2)*exp (-D)

variable {B D : ℝ}

theorem prepare_deck (hu : 8 ≤ U) (hp : U^Guard.A0 ≤ (p:ℝ))
    (hb : 1/U ≤ exp (-B)) (hd : exp (-D) ≤ 1/U^Guard.A0)
    (hh : 2^200 * (log U / log 2)^4 ≤ (H:ℝ))
    (ih : ∀ g : (Fin n → F) → F → ℂ, IsAdmissible g → Prepared g D L)
    {f : (Fin (n+1) → F) → F → ℂ} (hf : IsAdmissible f) (i : Fin (n+1)) :
    ∃ d : Deck n p H, d.Good i U L (loss U D) B f := by
  obtain ⟨E,T,he,ht,hv,hc⟩ := Guard.peel i hu hp hf
  have hi := fun P hP => ih P.g (hv P hP).adm
  unfold Prepared at hi
  choose! G R hg hr ha hcover using hi
  let Z := T.biUnion fun P => cylinder i (G P)
  let d : Deck n p H := ⟨E ∪ Z, codes H U T R⟩
  have hu' : 0 < U := by linarith
  refine ⟨d,?_,codes_card ht hr,fun _ => codes_sound hv ha,?_⟩
  · apply (Nat.cast_le.mpr (card_union_le E Z)).trans
    rw [Nat.cast_add,loss,add_mul,mul_assoc]
    apply add_le_add
    · rw [div_mul_eq_mul_div,one_mul]
      exact he.le
    exact (union_card T _ (fun P hP => cylinder_card i (hg P hP))).trans
      (mul_le_mul_of_nonneg_right ht (by positivity))
  · intro x hx r h
    obtain ⟨P,hP,hxP,heq⟩ := hc x (fun h' => hx (mem_union_left _ h')) r (hb.trans h)
    have hn : proj i x ∉ G P :=
      fun h' => hx (mem_union_right _ (mem_biUnion.mpr ⟨P,hP,cylinder_mem i h'⟩))
    have hs := Nat.cast_le (α:=ℝ) |>.mp (((hv P hP).size (proj i x)).trans hh)
    obtain ⟨c,hm,acc,he'⟩ := codes_cover hu' hP hxP hs (R:=R)
      (fun ξ hξ => hcover P hP _ hn ξ (hd.trans ((hv P hP).level _ _ hξ)))
    exact ⟨c,hm,acc,by rw [he']; exact heq⟩

end Scales.Double.Records
