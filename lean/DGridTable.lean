import DGridCube
import DTable
import Mathlib.Algebra.Order.Floor.Semiring

/-! A scalar table predicting the input mean, with a uniform finite alphabet. -/
noncomputable section
namespace Scales.Double.Grid
open Real Finset Scales.Upper.CubeDefs
open scoped BigOperators Classical

variable {s q p : ℕ} {A B : Type}
local notation "F" => ZMod p

lemma toTable (φ : F → A) (P : F → (Fin s → F) → ℝ)
    (hd : ∀ x h, 0 ≤ P x h ∧ P x h ≤ 1)
    (he : ∀ x h y k, (∀ ω : Vertex s, ω ≠ origin s →
        φ (x + offset h ω) = φ (y + offset k ω)) → P x h = P y k) :
    ∃ T : Table p s A, ∀ x h, T.eval x h = P x h := by
  let ψ (ω : Vertex s) (x : F) := if ω = origin s then φ 0 else φ x
  let word (x : F) (h : Fin s → F) := fun ω => ψ ω (x + offset h ω)
  let valid (a : Vertex s → A) (u : F × (Fin s → F)) := word u.1 u.2 = a
  let read (a : Vertex s → A) : F × (Fin s → F) :=
    if hc : ∃ u, valid a u then Classical.choose hc else 0
  let T : Table p s A := {
    phi := ψ
    psi := fun _ _ => φ 0
    phi0 := by simp [ψ]
    psi0 := fun _ => rfl
    test := fun a _ => P (read a).1 (read a).2
    unit := fun _ _ => hd _ _ }
  refine ⟨T, fun x h => ?_⟩
  have hv : valid (word x h) (read (word x h)) := by
    have hc : ∃ u, valid (word x h) u := ⟨(x,h),rfl⟩
    rw [show read (word x h) = Classical.choose hc from dite_eq_left hc]
    exact Classical.choose_spec hc
  apply he
  intro ω hw
  have hu := congrFun (show word (read (word x h)).1 (read (word x h)).2 = word x h from hv) ω
  simpa only [word,ψ,ite_eq_right hw] using hu

/-- A quantizer with uniform error at most 1/n on the unit interval. -/
def bin (n : ℕ) (x : ℝ) : Fin (n+1) :=
  ⟨min ⌊n*x⌋₊ n, Nat.lt_succ_of_le (min_le_right _ _)⟩

def value (n : ℕ) (b : Fin (n+1)) : ℝ := (b.val:ℝ) / n

lemma value_bounds {n : ℕ} (hn : 0 < n) (b : Fin (n+1)) :
    0 ≤ value n b ∧ value n b ≤ 1 := by
  unfold value
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast Nat.le_of_lt_succ b.isLt

lemma value_error {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    |x - value n (bin n x)| ≤ 1/(n:ℝ) := by
  have h₀ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hx.1)
  have h₁ := Nat.lt_floor_add_one ((n:ℝ)*x)
  have h₂ : ⌊(n:ℝ)*x⌋₊ ≤ n := Nat.cast_le (α := ℝ) |>.mp
    (h₀.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hx.2))
  simp only [value, bin, min_eq_left h₂]
  rw [abs_le]
  constructor <;> field_simp <;> simp only [mul_comm (n:ℝ) x] at * <;> linarith

variable [NeZero p] [Fintype B] [Nonempty B]

theorem table_select (hs : 0 < s) (hq : 0 < q) {n : ℕ} (hn : 0 < n)
    (Y : Fin s → F → F → B) (v : Fin s → F → F)
    (hy : ∀ i x u z, Y i (x+z) (u+v i z) = Y i x u)
    (T : (Fin s → B) → ℝ) (hT : ∀ z, 0 ≤ T z ∧ T z ≤ 1)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hqz : 1/(n:ℝ) ≤ t)
    (hlen : (s:ℝ) * log (Fintype.card B) < q * t^2) :
    ∃ P : Table p s (Cell s q → Fin (n+1)),
      (𝔼 x, 𝔼 h, |target Y T x - P.eval x h|) ≤ 4*t := by
  have hb (x) : 0 ≤ target Y T x ∧ target Y T x ≤ 1 := by
    exact ⟨expect_nonneg (fun _ _ => (hT _).1), expect_le univ_nonempty (fun _ _ => (hT _).2)⟩
  obtain ⟨i,D,hd,he,havg⟩ := select hs hq Y v hy T hT (fun x => bin n (target Y T x))
    (value n) ht ht' (fun x => (value_error hn (hb x)).trans hqz) hlen
  obtain ⟨φ,P,hP,hE,hp⟩ := freeze i (target Y T) (fun x => bin n (target Y T x)) D hd he havg
  obtain ⟨Q,hQ⟩ := toTable φ P hP hE
  exact ⟨Q,by simpa only [hQ] using hp⟩

#print axioms table_select
end Scales.Double.Grid
