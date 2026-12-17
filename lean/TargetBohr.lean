import PairSelection

/-!
# The conditional quadruple count and the prescribed affine restriction

Disintegrate both weighted pairs on their projected difference. The
second pair supplies a reference distribution. Empty fibres have zero
probability under the original measure.
-/

noncomputable section
namespace Scales.Upper.TargetBohr
open Finset Bohr LocalAffine CommonIncrements PairSelection
open scoped Classical

section Projection
variable {G X : Type} [Fintype G] [DecidableEq G] [Fintype X]
  (T : X → G) (Z : X → ℝ)

def proj (s : G) := ∑ x, if T x = s then Z x else 0

theorem proj_sum (f : G → ℝ) : ∑ s, proj T Z s * f s = ∑ x, Z x * f (T x) := by
  simp only [proj, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem proj_total : ∑ s, proj T Z s = ∑ x, Z x := by
  simpa using proj_sum T Z (fun _ => 1)

omit [Fintype G] in
theorem proj_nn (hz : ∀ x, 0 ≤ Z x) (s : G) : 0 ≤ proj T Z s :=
  sum_nonneg fun x _ => by split; exacts [hz x, le_rfl]

omit [Fintype G] in
theorem proj_pos (hz : ∀ x, 0 ≤ Z x) {x : X} (hx : Z x ≠ 0) :
    0 < proj T Z (T x) := by
  apply (lt_of_le_of_ne (hz x) (Ne.symm hx)).trans_le
  unfold proj
  simpa using single_le_sum (f := fun z => if T z = T x then Z z else 0)
    (fun z _ => by split; exacts [hz z,le_rfl]) (mem_univ x)

/-- Conditional law, with the zero subprobability law on empty fibres. -/
def kernel (hz : ∀ x, 0 ≤ Z x) : Fibres T where
  K := fun s x => (if T x = s then Z x else 0) / proj T Z s
  nn := fun s x => div_nonneg (by split; exacts [hz x,le_rfl]) (proj_nn T Z hz s)
  unit := by
    intro s
    simp only [div_eq_mul_inv, ← sum_mul]
    change proj T Z s * (proj T Z s)⁻¹ ≤ 1
    by_cases hs : proj T Z s = 0
    · simp [hs]
    · rw [mul_inv_cancel₀ hs]
  supp := by
    intro s z hk
    by_contra h
    simp [h] at hk

omit [Fintype G] in
theorem normal (hz : ∀ x, 0 ≤ Z x) : Normal (kernel T Z hz) (proj T Z) Z := by
  refine ⟨hz,?_,?_⟩
  · intro z
    by_cases h : Z z = 0
    · simp [kernel,h]
    · simp only [kernel, ite_true]
      exact mul_div_cancel₀ _ (proj_pos T Z hz h).ne'
  · intro s hs
    simp only [kernel, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hs

omit [Fintype G] in
theorem weighted (hz : ∀ x, 0 ≤ Z x) (s : G) (x : X) :
    proj T Z s * (kernel T Z hz).K s x = if T x = s then Z x else 0 := by
  split
  next h => rw [← h, (normal T Z hz).weight]
  next h => simp [kernel,h]

theorem collapse (hz : ∀ x, 0 ≤ Z x) (H : G → G → X → X → ℝ) :
    (∑ s, ∑ t, proj T Z s * proj T Z t * two (kernel T Z hz) s t (H s t)) =
      ∑ x, ∑ y, Z x * Z y * H (T x) (T y) x y := by
  let P := kernel T Z hz
  have he (s t : G) : proj T Z s * proj T Z t * two P s t (H s t) =
      ∑ x, ∑ y, if T x = s ∧ T y = t then Z x * Z y * H s t x y else 0 := by
    simp only [two, mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [show proj T Z s * proj T Z t * (P.K s x * (P.K t y * H s t x y)) =
      (proj T Z s * P.K s x) * (proj T Z t * P.K t y) * H s t x y by ring]
    rw [weighted, weighted]
    by_cases h : T x = s <;> by_cases h' : T y = t <;> simp [h,h']
  change (∑ s, ∑ t, proj T Z s * proj T Z t * two P s t (H s t)) = _
  simp only [he]
  simp_rw [sum_comm (s := (univ : Finset G)) (t := (univ : Finset X))]
  simp [ite_and]

end Projection

section Pairs
variable {G X : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype X]
    (T F : X → G) (Z : X → ℝ)

def diff (T : X → G) (x : X × X) : G := T x.2 - T x.1

def product (Z : X → ℝ) (x : X × X) : ℝ := Z x.1 * Z x.2

theorem projected_pair (u : G) :
    proj (diff T) (product Z) u = q (proj T Z) u := by
  unfold q
  rw [proj_sum T Z (fun s => proj T Z (s+u))]
  unfold proj
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [diff,product,sub_eq_iff_eq_add,mul_ite,mul_zero,add_comm u]

def failures (T F : X → G) (Z : X → ℝ) : ℝ :=
  ∑ x : X × X, ∑ y : X × X, if diff T y = diff T x ∧ diff F y ≠ diff F x
    then product Z x * product Z y else 0

def law (hz : ∀ x, 0 ≤ Z x) (u v : G) :=
  score (kernel (diff T) (product Z) (fun x => mul_nonneg (hz x.1) (hz x.2))) (diff F) u v

omit [Fintype G] in
theorem reference (hz : ∀ x, 0 ≤ Z x) : Reference (law T F Z hz) := by
  refine ⟨fun u v => (score_bounds _ _ _ _).1, fun u v => (score_bounds _ _ _ _).2, ?_⟩
  intro u a b hab
  let P := kernel (diff T) (product Z) (fun x => mul_nonneg (hz x.1) (hz x.2))
  unfold law score
  rw [← sum_add_distrib]
  apply le_trans _ (P.unit u)
  apply sum_le_sum
  intro x _
  by_cases h : diff F x = a
  · simp [h,hab,P]
  · simp only [h,ite_false,zero_add]
    split
    · exact le_rfl
    · exact P.nn _ _

theorem deficit (hz : ∀ x, 0 ≤ Z x) (u v : G) :
    q (proj T Z) u - q (proj T Z) u * law T F Z hz u v =
      ∑ y, if diff T y = u ∧ diff F y ≠ v then product Z y else 0 := by
  let hp := fun x : X × X => mul_nonneg (hz x.1) (hz x.2)
  rw [← projected_pair, law, score, mul_sum]
  conv_lhs => lhs; unfold proj
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  rw [mul_ite, weighted (diff T) (product Z) hp u y]
  by_cases h : diff F y = v <;> simp [h]

theorem energy_eq :
    energy (proj T Z) = ∑ x, product Z x * q (proj T Z) (diff T x) := by
  rw [← proj_sum (diff T) (product Z) (q (proj T Z))]
  simp only [projected_pair, energy, sq]

theorem conditional (hz : ∀ x, 0 ≤ Z x) :
    pairAvg (proj T Z) (miss (kernel T Z hz) F (law T F Z hz)) =
      failures T F Z / energy (proj T Z) := by
  let g := proj T Z
  let P := kernel T Z hz
  let R := law T F Z hz
  have hc : (∑ s, ∑ t, g s * g t * q g (t-s) *
        two P s t (fun x y => R (t-s) (F y-F x))) =
      ∑ x : X × X, product Z x * (q g (diff T x) * R (diff T x) (diff F x)) := by
    rw [Fintype.sum_prod_type]
    apply Eq.trans _ (collapse T Z hz (fun s t x y => q g (t-s)*R (t-s) (F y-F x)))
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro t _
    rw [mul_assoc (g s * g t)]
    congr 1
    simp only [two,P,mul_sum,mul_left_comm (q g (t-s))]
  unfold pairAvg miss
  simp only [mul_sub,mul_one,sum_sub_distrib]
  rw [pair_total, hc, energy_eq]
  congr 1
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [← mul_sub,deficit T F Z hz,mul_sum]
  simp only [mul_ite,mul_zero]

end Pairs

/-- Last half of the prescribed Bohr restriction. The projected fibre
bounds, the Bohr overlap estimate, and the weighted quadruple count
are the inputs. The two conditional laws are constructed from the weights. -/
theorem affine {p : ℕ} [Fact p.Prime] {X U : Type} [Fintype X] [Fintype U]
    [DecidableEq X] [DecidableEq U] {B C K : Finset (ZMod p)}
    {a b L ζ σ : ℝ} (ha : b^4 ≤ a) (hb : 0 < b) (hζ : 0 ≤ ζ)
    (Y : X → ℝ) (R : U → ℝ) (hY : ∀ y, 0 ≤ Y y) (hR : ∀ u, 0 ≤ R u)
    (hR' : 0 < ∑ u, R u) (hY' : b*p ≤ ∑ y, Y y)
    (t f : X → ZMod p) (t' f' : U → ZMod p)
    (ho : Overlap B C) (hC : ∀ d, Arc K ζ d → d ∈ C)
    (hσ : σ ≤ (1/2^100)*a^2) :
    let T := fun x : X × U => t x.1 + t' x.2
    let F := fun x : X × U => f x.1 + f' x.2
    let Z := fun x : X × U => Y x.1 * R x.2
    (∀ d ∈ B, Hyp (proj T Z) a L p σ d) →
    failures T F Z ≤ (1/2^100) * energy (proj T Z) →
    ∃ S : Finset X, b^5*p/4 ≤ ∑ y ∈ S, Y y ∧ (∀ y ∈ S, 0 < Y y) ∧
      ∀ (u v : ZMod p) (l : ℕ), 2 ≤ l → Arc K (ζ/l) v →
        ∃ A D : ZMod p, ∀ y ∈ S, ∀ j : ℕ, j < l → t y = u + v*j → f y = A + D*t y := by
  intro T F Z hh hfail
  have h := hh _ ho.1.choose_spec
  have hz : ∀ x, 0 ≤ Z x := fun x => mul_nonneg (hY _) (hR _)
  have hc := (conditional T F Z hz).le.trans ((div_le_iff₀ h.energy_pos).mpr hfail)
  obtain ⟨ψ,D,W,hd,hf,hm,hw⟩ := from_reference (kernel T Z hz) F ho.1 hh hσ
    (normal T Z hz) (reference T F Z hz) hc
  have htot : (∑ y, Y y) * (∑ u, R u) = a*L*p := by
    rw [← h.total, proj_total, Fintype.sum_prod_type, sum_mul]
    simp only [Z,mul_sum]
  exact prescribed ha hb hζ Y R hY hR hR' hY' htot t f t' f'
    (kernel T Z hz) ho hC hd hf W hw hm

#print axioms conditional
#print axioms affine

end Scales.Upper.TargetBohr
