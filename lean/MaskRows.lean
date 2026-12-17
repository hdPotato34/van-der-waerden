import Mask
import AdmissibleMask

/-! Apply the common mask to the coordinate lines of one graph. -/
noncomputable section
namespace Scales.Upper.MaskRows
open Finset Admissible Mask
open scoped BigOperators

def b (U : ℝ) := (1/(2*U)*(1/U)/2)^15000
private def scale (U : ℝ) (k : ℕ) := (1/(2*U)*(1/U)/2)^k
def exponent : ℕ := 10000000

theorem exponent_ge : 2 ≤ exponent := by decide

set_option maxRecDepth 4096 in
private theorem budget_aux {k exponent : ℕ} (e1 : (3*k) ≤ exponent)
    (e2 : (3*k+1)*200 ≤ exponent) (e3 : (3*k)*6+1 ≤ exponent) {U : ℝ} (hu : 8 ≤ U) :
    0 < scale U k ∧ scale U k ≤ 1 ∧ 1/scale U k ≤ U^exponent ∧
    (2/scale U k)^200 ≤ U^exponent ∧ 1/U^exponent ≤ (scale U k)^6/4 := by
  have h0 : 0 < U := by linarith
  have h1 : 1 ≤ U := by linarith
  have hb : 0 < scale U k := by unfold scale; positivity
  have hb' : scale U k ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    rw [div_le_iff₀ (by norm_num)]
    have hx : 1/(2*U) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hy : 1/U ≤ 1 := by rw [div_le_iff₀ h0]; linarith
    exact ((mul_le_of_le_one_right (by positivity) hy).trans hx).trans (by norm_num)
  have hi : 1/scale U k ≤ U^(3*k) := by
    rw [scale, ← inv_eq_one_div, ← inv_pow, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [inv_div, div_eq_mul_inv, mul_inv, inv_div, inv_div, div_one, div_one]
    calc
      _ = 4 * U^2 := by ring
      _ ≤ U * U^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := by ring
  have hj : 2/scale U k ≤ U^(3*k+1) := by
    rw [div_eq_mul_one_div, pow_succ' U (3*k)]
    exact mul_le_mul (by linarith) hi (by positivity) h0.le
  apply And.intro hb
  apply And.intro hb'
  apply And.intro (hi.trans (pow_le_pow_right₀ h1 e1))
  constructor
  · apply (pow_le_pow_left₀ (by positivity) hj 200).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ h1 e2
  · rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm, ← div_le_iff₀ (by positivity)]
    calc
      _ = 4 * (1/scale U k)^6 := by rw [div_eq_mul_one_div, div_pow, one_pow]
      _ ≤ U * (U^(3*k))^6 := mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hi _)
        (by positivity) h0.le
      _ ≤ _ := by
        rw [← pow_mul, ← pow_succ']
        exact pow_le_pow_right₀ h1 e3

theorem budget {U : ℝ} (hu : 8 ≤ U) :
    0 < b U ∧ b U ≤ 1 ∧ 1/b U ≤ U^exponent ∧
    (2/b U)^200 ≤ U^exponent ∧ 1/U^exponent ≤ (b U)^6/4 :=
  budget_aux (k := 15000) (by decide) (by decide) (by decide) hu

variable {p n : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

private theorem density (D : Finset (Fin (n+1) → F)) :
    (𝔼 h : Fin n → F, 𝔼 x, if Fin.cons x h ∈ D then (1:ℝ) else 0) =
      D.card / (p:ℝ)^(n+1) := by
  rw [expect_comm, ← expect_product', univ_product_univ]
  calc
    _ = 𝔼 z, if z ∈ D then (1:ℝ) else 0 :=
      Fintype.expect_equiv (Fin.consEquiv (n := n) (fun _ => F)) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, Nat.cast_pow]
      simp

def X (c : (Fin (n+1) → F) → F → ℂ) (h : Fin n → F) (x r : F) :=
  ‖c (Fin.cons x h) r‖^2

def ψ (f : (Fin (n+1) → F) → F) (h : Fin n → F) (x : F) := f (Fin.cons x h)

def w (c : (Fin (n+1) → F) → F → ℂ) (D : Finset (Fin (n+1) → F))
    (f : (Fin (n+1) → F) → F) (h : Fin n → F) (x : F) :=
  if Fin.cons x h ∈ D then X c h x (ψ f h x) else 0

theorem row {c : (Fin (n+1) → F) → F → ℂ} (hc : IsAdmissible c) (h : Fin n → F) :
    Row (X c h) := ⟨fun _ _ => sq_nonneg _, fun x => mass hc (Fin.cons x h)⟩

omit [Fact p.Prime] in
theorem weight (c : (Fin (n+1) → F) → F → ℂ) (D : Finset (Fin (n+1) → F))
    (f : (Fin (n+1) → F) → F) (h : Fin n → F) (x : F) :
    0 ≤ w c D f h x ∧ w c D f h x ≤ X c h x (ψ f h x) := by
  unfold w
  split
  · exact ⟨sq_nonneg _, le_rfl⟩
  · exact ⟨le_rfl, sq_nonneg _⟩

theorem choose_mask {U : ℝ} (hu : 8 ≤ U) (hp : U^exponent ≤ (p:ℝ))
    {c : (Fin (n+1) → F) → F → ℂ} (hc : IsAdmissible c)
    (D : Finset (Fin (n+1) → F)) (f : (Fin (n+1) → F) → F)
    (hd : (p:ℝ)^(n+1)/(2*U) ≤ (D.card:ℝ))
    (hf : ∀ z ∈ D, 1/U ≤ ‖c z (f z)‖) :
    ∃ (W : F → F → ℝ) (S : Finset (Fin n → F)),
      (∀ x r, 0 ≤ W x r ∧ W x r ≤ 1) ∧
      IsAdmissible (masked c W) ∧ b U * (p:ℝ)^n ≤ S.card ∧
      ∀ h ∈ S, retained (X c h) (onGraph (ψ f h) (w c D f h)) W (b U) := by
  have h0 : 0 < U := by linarith
  have hp0 : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ht : 1/(2*U) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hg : 1/U ≤ 1 := by rw [div_le_iff₀ h0]; linarith
  have hd' : 1/(2*U) * (1/U)^2 ≤ 𝔼 h, 𝔼 x, w c D f h x := by
    have hh : 1/(2*U) ≤ 𝔼 h : Fin n → F, 𝔼 x, if Fin.cons x h ∈ D then (1:ℝ) else 0 := by
      rw [density, le_div_iff₀ (by positivity), one_div, inv_mul_eq_div]
      exact hd
    apply (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans
    simp only [expect_mul]
    apply expect_le_expect
    intro h _
    apply expect_le_expect
    intro x _
    unfold w
    split
    · rename_i hx
      rw [one_mul]
      exact pow_le_pow_left₀ (by positivity) (hf _ hx) _
    · rw [zero_mul]
  have hprod (h : Fin n → F) := product hc (Fin.cons 0 h) 0 (ψ f h) (w c D f h)
    (by positivity : 0 ≤ 1/U) (fun x => (weight _ _ _ h x).1)
    (fun t hn => by
      have he : Function.update (Fin.cons 0 h : Fin (n+1) → F) 0 t = Fin.cons t h := by
        funext j
        cases j using Fin.cases <;> simp
      rw [he]
      exact hf _ (by by_contra hd; exact hn (by simp [w,hd])))
  obtain ⟨u,s,S,hW,hS,hr⟩ := common (by positivity) ht (by positivity) hg
    ((budget hu).2.2.1.trans hp) (X c) (ψ f) (w c D f) (row hc)
    (weight c D f) hd' hprod
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, le_div_iff₀ (by positivity)] at hS
  exact ⟨mask s, S, mask_bounds s, closed hc hW, hS, hr⟩

#print axioms budget
#print axioms choose_mask
end Scales.Upper.MaskRows
