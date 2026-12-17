import DApprox
import JointParts

/-! A group of rounded values for each invariant direction.
Each punctured vertex can be read from any group for which its bit is true. -/

noncomputable section
namespace Scales.Double.General
open Scales.Upper Scales.Upper.CubeDefs Finset Real
open scoped BigOperators Classical

variable {p s a R C : ℕ} {δ K ε X : ℝ}
local notation "F" => ZMod p

open VectorGrid

abbrev Alphabet (s a : ℕ) (δ : ℝ) := Vertex s → Label a δ

def encode (g : Fin a → F → ℝ) (δ : ℝ) (i : Fin s) (x : F) (h : Fin s → F) :
    Alphabet s a δ := fun ω j =>
  if ω i then Grid.bin (bins δ) ((1+g j (x+offset h ω))/2) else 0

def direction (i : Fin s) (z : F) (k : Fin s) : F := if k = i then -z else 0

theorem offset_move (i : Fin s) (h : Fin s → F) (z : F) (ω : Vertex s) (hi : ω i = true) :
    offset (h + direction i z) ω = offset h ω - z := by
  have hh (k) : (if ω k then (h+direction i z) k else 0) =
      (if ω k then h k else 0) + (if k = i then -z else 0) := by
    by_cases hk : k = i
    · subst k
      simp [direction,hi]
    simp [direction,hk]
  unfold offset
  simp only [hh,sum_add_distrib]
  simp [sub_eq_add_neg]

theorem invariant (g : Fin a → F → ℝ) (δ : ℝ)
    (i : Fin s) (x : F) (h : Fin s → F) (z : F) :
    encode g δ i (x+z) (h+direction i z) = encode g δ i x h := by
  funext ω j
  unfold encode
  split
  next hi =>
    rw [offset_move i h z ω hi,show x+z+(offset h ω-z) = x+offset h ω by abel]
  rfl

theorem bit_exists {ω : Vertex s} (h : ω ≠ origin s) : ∃ i, ω i = true := by
  by_contra! hn
  exact h (funext fun i => Bool.eq_false_iff.mpr (hn i))

def read (b : Fin s → Alphabet s a δ) (ω : Vertex s) (j : Fin a) :=
  if h : ω ≠ origin s then
    2*Grid.value (bins δ) (b (bit_exists h).choose ω j)-1
  else 0

theorem read_unit (hd : 0 < δ) (b : Fin s → Alphabet s a δ) (ω : Vertex s) (j : Fin a) :
    |read b ω j| ≤ 1 := by
  unfold read
  split
  next h =>
    obtain ⟨h₁,h₂⟩ := Grid.value_bounds (bins_spec hd).1 (b (bit_exists h).choose ω j)
    rw [abs_le]
    constructor <;> linarith
  norm_num

theorem read_approx (g : Fin a → F → ℝ) (hg : ∀ j x, |g j x| ≤ 1) (hd : 0 < δ)
    (x : F) (h : Fin s → F) {ω : Vertex s} (hω : ω ≠ origin s) (j : Fin a) :
    |g j (x+offset h ω) - read (fun i => encode g δ i x h) ω j| ≤ δ := by
  rw [read,dite_eq_left hω,encode,ite_eq_left (bit_exists hω).choose_spec]
  have h₀ := abs_le.mp (hg j (x+offset h ω))
  have h' := Grid.value_error (bins_spec hd).1
    (show 0 ≤ (1+g j (x+offset h ω))/2 ∧ (1+g j (x+offset h ω))/2 ≤ 1 by
      constructor <;> linarith)
  obtain ⟨hl,hu⟩ := abs_le.mp (h'.trans (bins_spec hd).2)
  rw [abs_le]
  constructor <;> linarith

theorem alphabet_bound (s a : ℕ) (hd : 0 < δ) (hd' : δ ≤ 1/4) :
    (∑ _i : Fin s, log (Fintype.card (Alphabet s a δ))) ≤
      s * ((2:ℝ)^s * (a * log (8/δ))) := by
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold Alphabet
  rw [Fintype.card_fun,Nat.cast_pow,log_pow]
  have he : (Fintype.card (Vertex s):ℝ) = 2^s := by simp [Vertex]
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (label_size a hd hd') (by positivity)) (by positivity)

end Scales.Double.General
