import DInitialArc

/-! The exceptional set of physical points has a permanent score of −1.
The temporary omitted set on a subbox instead receives the stage penalty. -/
noncomputable section
namespace Scales.Double.Initial
open Scales.Upper Transfer Transport Transport.Walk Delete Finset Real
open scoped Classical BigOperators

variable {n p W v : ℕ} {X : Type}
local notation "F" => ZMod p
local notation "Pt" => Fin n → F

def marked (E : Finset X) (g : X → ℝ) (x : X) := if x ∈ E then -1 else g x

theorem marked_unit {g : X → ℝ} (E : Finset X) (h : ∀ x, |g x| ≤ 1) :
    ∀ x, |marked E g x| ≤ 1 := by
  intro x
  unfold marked
  split <;> simp [h x]

theorem marked_mean [Fintype X] [Nonempty X] {g : X → ℝ} {E : Finset X} {α : ℝ}
    (h : ∀ x, |g x| ≤ 1) (he : (E.card:ℝ) ≤ α/4 * Fintype.card X) :
    (𝔼 x, g x) ≤ (𝔼 x, marked E g x) + α/2 := by
  have h0 : (𝔼 x, g x) ≤ 𝔼 x, (marked E g x + 2*reject (x ∉ E)) := by
    refine expect_le_expect fun x _ => ?_
    by_cases hx : x ∈ E
    · simp [reject,marked,hx]
      linarith [(abs_le.mp (h x)).2]
    · simp [reject,marked,hx]
  have h1 : miss (fun x => x ∉ E) ≤ α/4 := by
    rw [miss_card, div_le_iff₀ (by positivity)]
    apply le_trans _ he
    apply le_of_eq
    congr 2
    ext
    simp
  rw [expect_add_distrib,← mul_expect] at h0
  unfold miss at h1
  linarith

theorem miss_omitted [Fintype X] (E : Finset X) :
    miss (fun x => x ∈ E) = (omitted E:ℝ)/Fintype.card X := by
  rw [miss_card,omitted]
  congr 3
  ext
  simp

theorem point_physical [NeZero W] (a : Pt) (v : ℕ) (z : Index W n) :
    Order.point a v z = physical a (v:F) z := by
  funext i
  rw [physical_coords]
  rfl

theorem cut_payoff [NeZero W] {g : (Pt) → ℝ} (Λ : (Pt) → Finset F)
    (a : Pt) (E : Finset (Pt)) (Z : Finset (Index W n))
    (hg : ∀ x, |g x| ≤ 1)
    (h : ∀ z ∈ Z, physical a (v:F) z ∉ E →
      LocalAffine.Arc (Λ (physical a (v:F) z)) (1/(W:ℝ)^2) (v:F)) :
    payoff (marked E g) a v Z 2 ≤ 𝔼 z : Index W n, Order.cut Λ g v W (Order.point a v z) := by
  unfold payoff
  rw [mul_div_assoc,← miss_omitted]
  unfold miss
  rw [mul_expect,← expect_sub_distrib]
  refine expect_le_expect fun z _ => ?_
  rw [point_physical]
  let x := physical a (v:F) z
  have hm : -1 ≤ Order.cut Λ g v W x := by
    unfold Order.cut
    split
    · exact (abs_le.mp (hg x)).1
    · exact le_rfl
  by_cases hz : z ∈ Z
  · by_cases hx : x ∈ E
    · simpa [reject,marked,hz,show physical a (v:F) z ∈ E from hx] using hm
    · have hh := h z hz hx
      rw [Order.cut,ite_eq_left hh]
      simp [marked,reject,hz,show physical a (v:F) z ∉ E from hx]
  · apply le_trans _ hm
    simp only [reject,ite_eq_right hz,mul_one]
    have h' := (abs_le.mp (marked_unit E hg x)).2
    change marked E g x - 2 ≤ -1
    linarith

#print axioms cut_payoff
end Scales.Double.Initial
