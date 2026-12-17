import ScalarWeyl
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp

/-! Simultaneous linear return, and sizes of integer boxes. -/

noncomputable section
namespace Scales.Upper.Return
open Finset

variable {t : ℕ}

def dot (a : Fin t → ℤ) (β : Fin t → ℝ) : ℝ := ∑ i, (a i : ℝ) * β i

def small (B : ℕ) (a : Fin t → ℤ) : Prop := ∀ i, |a i| ≤ (B : ℤ)

def near (x δ : ℝ) : Prop := ∃ b : ℤ, |x-b| ≤ δ

lemma near.mono {x δ δ' : ℝ} (h : near x δ) (he : δ ≤ δ') : near x δ' := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,hb.trans he⟩

lemma near.add {x y δ ε : ℝ} (h : near x δ) (g : near y ε) : near (x+y) (δ+ε) := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := g
  refine ⟨b+c, ?_⟩
  rw [Int.cast_add, show x + y - (b + c : ℝ) = (x - b) + (y - c) by ring]
  exact (abs_add_le _ _).trans (add_le_add hb hc)

lemma near.mul {x δ : ℝ} (h : near x δ) (j : ℕ) : near (j*x) (j*δ) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨j*b, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

lemma dot_scale (a : Fin t → ℤ) (j : ℝ) (β : Fin t → ℝ) :
    dot a (fun i => j * β i) = j * dot a β := by
  unfold dot
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

private def bin (L : ℕ) (hL : 0 < L) (x : ℝ) : Fin L :=
  ⟨⌊(L : ℝ) * Int.fract x⌋₊, by
    rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))]
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) (by exact_mod_cast hL : 0 < (L : ℝ))⟩

private lemma bin_eq {L : ℕ} {hL : 0 < L} {x y : ℝ} (h : bin L hL x = bin L hL y) :
    near (x-y) (1 / L) := by
  have hx := Nat.floor_le (mul_nonneg (Nat.cast_nonneg L : 0 ≤ (L:ℝ)) (Int.fract_nonneg x))
  have hy := Nat.floor_le (mul_nonneg (Nat.cast_nonneg L : 0 ≤ (L:ℝ)) (Int.fract_nonneg y))
  have hx' := Nat.lt_floor_add_one ((L:ℝ)* Int.fract x)
  have hy' := Nat.lt_floor_add_one ((L:ℝ)* Int.fract y)
  have he := congrArg Fin.val h
  simp only [bin] at he
  rw [he] at hx hx'
  refine ⟨⌊x⌋ - ⌊y⌋, ?_⟩
  rw [Int.cast_sub, show x-y-((⌊x⌋:ℝ)-⌊y⌋) = Int.fract x - Int.fract y by
    unfold Int.fract; ring, le_div_iff₀ (by positivity), ← abs_of_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L)]
  rw [← abs_mul]
  apply abs_le.mpr
  constructor <;> linarith

theorem linear {L : ℕ} (hL : 0 < L) (β : Fin t → ℝ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ L^t ∧ ∀ i, near (j * β i) (1 / L) := by
  let f (u : Fin (L^t+1)) (i : Fin t) := bin L hL ((u.val:ℝ)*β i)
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp)
  wlog h : v < u generalizing u v
  · exact this v u huv.symm he.symm (lt_of_le_of_ne (le_of_not_gt h) huv)
  refine ⟨u.val-v.val, by omega, by omega, fun i => ?_⟩
  rw [Nat.cast_sub h.le, sub_mul]
  exact bin_eq (congrFun he i)

lemma box {ι : Type} [Fintype ι] {B : ℕ} (u : ι → Fin t → ℤ)
    (hi : Function.Injective u) (hb : ∀ x, small B (u x)) :
    Fintype.card ι ≤ (2*B+1)^t := by
  let f (x : ι) (i : Fin t) : Fin (2*B+1) :=
    ⟨(u x i + (B:ℤ)).toNat, by have := abs_le.mp (hb x i); omega⟩
  have hf : Function.Injective f := by
    intro x y h
    apply hi
    funext i
    have he := congrArg Fin.val (congrFun h i)
    dsimp [f] at he
    have := abs_le.mp (hb x i)
    have := abs_le.mp (hb y i)
    omega
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf

#print axioms linear
#print axioms box
end Scales.Upper.Return
