import DEntProject
import DGuardPiece

/-!
# Coding guards on an axis

Each occupied slot names a lower-dimensional record and one integer
phase bin. An unoccupied slot carries no guard.
-/

noncomputable section
namespace Scales.Double.Records
open Finset Function Scales.Upper Real
open scoped Classical BigOperators

variable {p n H : ℕ} [Fact p.Prime] {U L δ : ℝ}
local notation "F" => ZMod p
local notation "X" => Fin (n+1) → ZMod p
local notation "Y" => Fin n → ZMod p

def bin (B : ℝ) (x : F) := ⌊B * x.val / p⌋₊

theorem bin_lt {B : ℝ} (h : 0 < B) (x : F) : bin B x < ⌈B⌉₊ := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  apply Nat.cast_lt (α := ℝ) |>.mp
  apply (Nat.floor_le (by positivity : 0 ≤ B*x.val/p)).trans_lt
  apply lt_of_lt_of_le _ (Nat.le_ceil B)
  rw [div_lt_iff₀ hp]
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (ZMod.val_lt x)) h

theorem bin_diff {B : ℝ} (h : 0 < B) {x y : F} (he : bin B x = bin B y) :
    Quiet (x-y) (1/B) := by
  refine ⟨(x.val:ℤ)-y.val,by simp,?_⟩
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have aux (z : F) : (bin B z:ℝ)*p ≤ B*z.val ∧ B*z.val < ((bin B z:ℝ)+1)*p :=
    ⟨(le_div_iff₀ hp).mp (Nat.floor_le (by positivity)),
      (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)⟩
  have hx := aux x
  rw [he] at hx
  have hy := aux y
  push_cast
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h]
  rcases le_total (x.val:ℝ) y.val with ht | ht
  · rw [abs_of_nonpos (sub_nonpos.mpr ht)]
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr ht)]
  linarith

def omitAxis (i : Fin (n+1)) : Fin n ↪ Fin (n+1) :=
  ⟨i.succAbove, Fin.succAbove_right_injective⟩

def proj (i : Fin (n+1)) (x : X) : Y := x ∘ omitAxis i

omit [Fact p.Prime] in
theorem proj_update (i : Fin (n+1)) (x : X) (u : F) :
    proj i (update x i u) = proj i x := by
  funext j
  exact update_of_ne (Fin.succAbove_ne i j) _ _

omit [Fact p.Prime] in
theorem insert_proj (i : Fin (n+1)) (x : X) (u : F) :
    i.insertNth u (proj i x) = update x i u := by
  funext j
  cases j using i.succAboveCases with
  | x => simp
  | p j => simp [proj,omitAxis]

abbrev Ticket (n p : ℕ) := Record (Fin n) p × ℕ
abbrev Code (n p H : ℕ) := Guard.Piece n p × (Fin H → Option (Ticket n p))

def Accept (U : ℝ) (i : Fin (n+1)) (c : Code n p H) (x : X) :=
  x ∈ c.1.dom ∧
  (∀ k R a, c.2 k = some (R,a) →
    R.dom (proj i x) ∧ bin (U^Guard.A0) (R.root.val (proj i x) * x i) = a) ∧
  (∀ ξ ∈ c.1.K (proj i x), ∃ k R a, c.2 k = some (R,a) ∧ R.root.val (proj i x) = ξ)

theorem accept_arc {i : Fin (n+1)} {x : X} {c : Code n p H} (hu : 0 < U)
    {a b : F} (ha : Accept U i c (update x i a)) (hb : Accept U i c (update x i b)) :
    LocalAffine.Arc (c.1.K (proj i x)) (1/U^Guard.A0) (a-b) := by
  unfold Accept at ha hb
  simp only [proj_update, update_self] at ha hb
  intro ξ hξ
  obtain ⟨k,R,t,he,rfl⟩ := ha.2.2 ξ hξ
  rw [mul_sub]
  exact (bin_diff (pow_pos hu _) (((ha.2.1 k R t he).2).trans
    (hb.2.1 k R t he).2.symm)).near_val

end Scales.Double.Records
