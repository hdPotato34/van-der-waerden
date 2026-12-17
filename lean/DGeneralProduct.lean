import DGeneralAlphabet

/-! The mean of the rounded products differs by at most one
rounding error per punctured vertex. -/
noncomputable section
namespace Scales.Double.General
open Scales.Upper Scales.Upper.CubeDefs Finset Real
open scoped BigOperators Classical

variable {p s a R C : ℕ} {δ K ε X : ℝ}
local notation "F" => ZMod p

open VectorGrid Dualize

theorem product_unit {I : Type} (S : Finset I) {g : I → ℝ} (h : ∀ i, |g i| ≤ 1) :
    |∏ i ∈ S, g i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => h i)

theorem product_error {I : Type} (S : Finset I) {f g : I → ℝ}
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1)
    (h : ∀ i ∈ S, |f i - g i| ≤ δ) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ S.card*δ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    let a := ∏ i ∈ S, f i
    let b := ∏ i ∈ S, g i
    change |f i * a - g i * b| ≤ _
    rw [show f i * a - g i * b = f i * (a-b) + (f i-g i)*b by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add
      ((mul_le_of_le_one_left (abs_nonneg _) (hf i)).trans (ih fun j hj => h j (mem_insert_of_mem hj)))
      ((mul_le_of_le_one_right (abs_nonneg _) (product_unit S hg)).trans (h i (mem_insert_self ..)))

def productTable (s a : ℕ) (δ : ℝ) (b : Fin s → Alphabet s a δ) (j : Fin a) :=
  (1 + ∏ ω ∈ univ.erase (origin s), read b ω j)/2

theorem table_unit (s a : ℕ) (hd : 0 < δ)
    (b : Fin s → Alphabet s a δ) (j : Fin a) :
    0 ≤ productTable s a δ b j ∧ productTable s a δ b j ≤ 1 := by
  have h := abs_le.mp (product_unit (univ.erase (origin s)) (fun ω => read_unit hd b ω j))
  unfold productTable
  constructor <;> linarith

variable [NeZero p]

def rounded (s : ℕ) (g : Fin a → F → ℝ) (δ : ℝ) :=
  target (encode (s:=s) g δ) (productTable s a δ)

theorem dual_close (g : Fin a → F → ℝ) (hg : ∀ j x, |g j x| ≤ 1) (hd : 0 < δ)
    (s : ℕ) (x : F) (j : Fin a) :
    |dual s (g j) x - (2 * rounded s g δ x j - 1)| ≤ (2:ℝ)^s * δ := by
  let f (h : Fin s → F) (ω : Vertex s) := g j (x+offset h ω)
  let b (h : Fin s → F) (ω : Vertex s) := read (fun i => encode g δ i x h) ω j
  let S := univ.erase (origin s)
  have he : 2 * rounded s g δ x j - 1 = 𝔼 h, ∏ ω ∈ S, b h ω := by
    change 2 * (𝔼 h, (1 + ∏ ω ∈ S, b h ω)/2) - 1 = _
    rw [← expect_div,expect_add_distrib,Fintype.expect_const]
    ring
  rw [he]
  change |(𝔼 h, ∏ ω ∈ S, f h ω) - 𝔼 h, ∏ ω ∈ S, b h ω| ≤ _
  rw [← expect_sub_distrib,← Real.norm_eq_abs]
  apply (RCLike.norm_expect_le (K:=ℝ)).trans
  apply expect_le univ_nonempty
  intro h _
  rw [Real.norm_eq_abs]
  have hcard : (S.card:ℝ) ≤ (2:ℝ)^s := by
    have hh := card_le_univ S
    simp only [Vertex,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hh
    exact_mod_cast hh
  apply le_trans _ (mul_le_mul_of_nonneg_right hcard hd.le)
  exact product_error S (f:=f h) (g:=b h) (fun ω => hg _ _)
    (fun ω => read_unit hd _ ω j) (fun ω hω => read_approx g hg hd x h (mem_erase.mp hω).1 j)

end Scales.Double.General
