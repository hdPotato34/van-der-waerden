import CommonIncrements
import Mathlib.Data.Finset.Max

/-!
# Selecting a starting fibre and a common increment

At each projected position we use the distribution of the increment
of an independently shifted edge. Its missing probability mass counts
as a failure. The collision probability of two such distributions is
bounded by their best agreement with a fixed increment.
-/

noncomputable section
namespace Scales.Upper.PairSelection
open Finset Bohr LocalAffine CommonIncrements
open scoped Classical

variable {G X : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype X]
  {g : G → ℝ} {a L p σ : ℝ} {d : G} {T : X → G}

omit [DecidableEq G] in
theorem pin (h : Hyp g a L p σ d) (e : G → G → ℝ)
    (he : ∀ s t, 0 ≤ e s t) {b : ℝ} (hb : 0 < b) (hm : pairAvg g e ≤ b/4) :
    ∃ s, a^3*L^3*p^2/2 ≤ mass g s ∧ marginalAvg g s (e s) ≤ b := by
  by_contra! hn
  let low := fun s => if mass g s < a^3*L^3*p^2/2 then (1:ℝ) else 0
  have hrow (s : G) :
      b * (∑ t, g s * g t * q g (t-s)) ≤
        (∑ t, g s * g t * q g (t-s) * e s t) +
        b * (∑ t, g s * g t * q g (t-s) * low s) := by
    by_cases hs : mass g s < a^3*L^3*p^2/2
    · simp only [low, hs, ite_true, mul_one]
      exact le_add_of_nonneg_left (sum_nonneg fun t _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (h.nn _) (h.nn _)) (h.q_nn _)) (he s t))
    · have hh := hn s (le_of_not_gt hs)
      rw [marginalAvg, lt_div_iff₀ (h.mass_pos (le_of_not_gt hs))] at hh
      have hh' := mul_le_mul_of_nonneg_left hh.le (h.nn s)
      unfold mass at hh'
      simp only [low, hs, ite_false, mul_zero, sum_const_zero, add_zero]
      simp only [mul_sum, mul_assoc] at hh' ⊢
      simpa only [mul_left_comm (g s) b] using hh'
  have hh := sum_le_sum (s := univ) (fun s _ => hrow s)
  rw [← mul_sum, pair_total, sum_add_distrib, ← mul_sum] at hh
  have hlow : pairAvg g (fun s _ => low s) ≤ 1/2 := h.low_mass
  rw [pairAvg, div_le_iff₀ h.energy_pos] at hlow hm
  linarith only [hh,hm,mul_le_mul_of_nonneg_left hlow hb.le,mul_pos hb h.energy_pos]

variable (P : Fibres T) (f : X → G)

def delta (s d c : G) := ∑ y, P.K s y * score P f (s+d) (f y + c)

def gap (d s t : G) : ℝ := 1 - ∑ c, delta P f s d c * delta P f t d c

omit [Fintype G] in
theorem delta_bounds (s d c : G) : 0 ≤ delta P f s d c ∧ delta P f s d c ≤ 1 := by
  refine ⟨sum_nonneg fun y _ => mul_nonneg (P.nn _ _) (score_bounds _ _ _ _).1, ?_⟩
  exact (sum_le_sum fun y _ => mul_le_of_le_one_right (P.nn s y)
    (score_bounds P f (s+d) (f y+c)).2).trans (P.unit s)

theorem delta_mass (s d : G) : ∑ c, delta P f s d c ≤ 1 := by
  have hrow (y : X) : (∑ c, score P f (s+d) (f y+c)) ≤ 1 := by
    unfold score
    rw [sum_comm]
    apply le_trans _ (P.unit (s+d))
    apply sum_le_sum
    intro z _
    rw [sum_eq_single (f z - f y)]
    · rw [ite_eq_left (by abel)]
    · intro c _ hc
      exact ite_eq_right (fun h => hc (by rw [h]; abel))
    · simp
  unfold delta
  rw [sum_comm]
  simp only [← mul_sum]
  exact (sum_le_sum fun y _ => mul_le_of_le_one_right (P.nn s y) (hrow y)).trans
    (P.unit s)

theorem gap_nonneg (d s t : G) : 0 ≤ gap P f d s t := by
  apply sub_nonneg.mpr
  exact (sum_le_sum fun c _ => mul_le_of_le_one_right (delta_bounds P f s d c).1
    (delta_bounds P f t d c).2).trans (delta_mass P f s d)

theorem best (h : Hyp g a L p σ d) {x : G} (hx : a^3*L^3*p^2/2 ≤ mass g x) (e : G) :
    ∃ c : G, marginalAvg g x (fun t => 1 - delta P f t e c) ≤
      marginalAvg g x (gap P f e x) := by
  let u := fun c => marginalAvg g x (fun t => delta P f t e c)
  obtain ⟨c,_,hc⟩ := univ.exists_max_image u univ_nonempty
  have hd : 0 ≤ u c := div_nonneg (sum_nonneg fun t _ =>
    mul_nonneg (mul_nonneg (h.nn _) (h.q_nn _)) (delta_bounds P f t e c).1) (h.mass_pos hx).le
  have hh : (∑ i, delta P f x e i * u i) ≤ u c := by
    apply le_trans (sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (hc i hi) (delta_bounds P f x e i).1))
    rw [← sum_mul]
    exact mul_le_of_le_one_left hd (delta_mass P f x e)
  refine ⟨c, ?_⟩
  simp only [u, gap, marginalAvg, mul_sub, sum_sub_distrib, sub_div] at hh ⊢
  apply sub_le_sub_left _ _
  apply le_trans _ hh
  apply le_of_eq
  simp only [div_eq_mul_inv, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro t _
  ring

omit [Fintype G] in
theorem score_eq (ψ : G → G) (s d : G) :
    (∑ y, P.K s y * err P f ψ d y) ≤ 1 - delta P f s d (ψ d) := by
  unfold err delta
  have he (y : X) : P.K s y * (1 - score P f (T y+d) (f y + ψ d)) =
      P.K s y - P.K s y * score P f (s+d) (f y + ψ d) := by
    by_cases h : P.K s y = 0
    · simp [h]
    · rw [P.supp _ _ h, mul_sub, mul_one]
  simp only [he, sum_sub_distrib]
  exact sub_le_sub (P.unit s) le_rfl

/-- Select one starting position and then the best common increment
for each shift. The hypothesis bounds the mismatch probability of two
independent edges with the prescribed projected pair law. -/
theorem from_pairs {B : Finset G} (hB : B.Nonempty)
    (hh : ∀ d ∈ B, Hyp g a L p σ d) (hσ : 4*σ/a^2 ≤ 1/1024)
    {Z : X → ℝ} (hn : Normal P g Z)
    (hm : ∀ d ∈ B, pairAvg g (gap P f d) ≤ 1/131072) :
    ∃ (ψ : G → G) (D : Finset G) (W : Finset X), Dense B D ∧ Freiman D ψ ∧
      a^2*L*p/4 ≤ ∑ y ∈ W, Z y ∧ ∀ y ∈ W, Dense B (good P f D ψ y) := by
  have hp : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr hB
  let d := hB.choose
  have h := hh d hB.choose_spec
  let e := fun s t => ∑ k ∈ B, gap P f k s t
  have he : pairAvg g e ≤ (B.card / 32768 : ℝ)/4 := by
    have he' : pairAvg g e = ∑ k ∈ B, pairAvg g (gap P f k) := by
      simp only [e, pairAvg, mul_sum, div_eq_mul_inv, sum_mul]
      simp_rw [sum_comm (s := univ) (t := B)]
    rw [he']
    apply le_trans (sum_le_sum hm)
    rw [sum_const, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have hnn (s t : G) : 0 ≤ e s t := sum_nonneg fun k _ => gap_nonneg _ _ _ _ _
  obtain ⟨x,hx,havg⟩ := pin h e hnn (by positivity : 0 < (B.card:ℝ)/32768) he
  choose ψ hψ using best P f h hx
  refine ⟨ψ,from_marginal hB hh hσ hx hn ?_⟩
  calc
    _ ≤ ∑ k ∈ B, marginalAvg g x (gap P f k x) := by
      apply sum_le_sum
      intro k _
      apply le_trans _ (hψ k)
      rw [hn.eq]
      apply div_le_div_of_nonneg_right _ (h.mass_pos hx).le
      exact sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (score_eq P f ψ s k) (mul_nonneg (h.nn _) (h.q_nn _))
    _ = marginalAvg g x (e x) := by
      simp only [marginalAvg, e, mul_sum, div_eq_mul_inv, sum_mul]
      rw [sum_comm]
    _ ≤ _ := havg

#print axioms pin
#print axioms best
#print axioms from_pairs

section Reference

/-- Subprobability kernel of the second pair's value difference given
its projected difference. Only two disjoint outputs are tested at once. -/
structure Reference (R : G → G → ℝ) : Prop where
  nn : ∀ u a, 0 ≤ R u a
  bound : ∀ u a, R u a ≤ 1
  disjoint : ∀ u a b, a ≠ b → R u a + R u b ≤ 1

variable {R : G → G → ℝ}

def two (s t : G) (H : X → X → ℝ) : ℝ :=
  ∑ x, P.K s x * ∑ y, P.K t y * H x y

def miss (R : G → G → ℝ) (s t : G) :=
  1 - two P s t (fun x y => R (t-s) (f y - f x))

omit [Fintype G] [DecidableEq G] [AddCommGroup G] in
private theorem combine (s : G) {A C : X → ℝ} {b : ℝ} (hb : b ≤ 1)
    (h : ∀ z, A z + b ≤ 1 + C z) :
    (∑ z, P.K s z * A z) + b ≤ 1 + ∑ z, P.K s z * C z := by
  have he := sum_le_sum (s := univ) (fun z _ => mul_le_mul_of_nonneg_left (h z) (P.nn s z))
  simp only [mul_add, mul_one, sum_add_distrib, ← sum_mul] at he
  linarith only [he,mul_nonneg (sub_nonneg.mpr (P.unit s)) (sub_nonneg.mpr hb)]

omit [Fintype G] [DecidableEq G] [AddCommGroup G] in
private theorem combine_two (s t : G) {A C : X → X → ℝ} {b : ℝ} (hb : b ≤ 1)
    (h : ∀ x y, A x y + b ≤ 1 + C x y) :
    two P s t A + b ≤ 1 + two P s t C :=
  combine P s hb (fun x => combine P t hb (h x))

omit [Fintype G] [DecidableEq G] in
theorem report_bound (hr : Reference R) (s t : G) :
    0 ≤ two P s t (fun x y => R (t-s) (f y - f x)) ∧
      two P s t (fun x y => R (t-s) (f y - f x)) ≤ 1 := by
  constructor
  · exact sum_nonneg fun _ _ => mul_nonneg (P.nn _ _) (sum_nonneg fun _ _ =>
      mul_nonneg (P.nn _ _) (hr.nn _ _))
  · apply le_trans _ (P.unit s)
    apply sum_le_sum
    intro x _
    apply mul_le_of_le_one_right (P.nn _ _)
    exact (sum_le_sum fun y _ => mul_le_of_le_one_right (P.nn _ _) (hr.bound _ _)).trans
      (P.unit t)

theorem collision (s t d : G) :
    (∑ c, delta P f s d c * delta P f t d c) =
      two P s t (fun x y => two P (s+d) (t+d)
        (fun z w => if f w - f z = f y - f x then 1 else 0)) := by
  have he : (∑ c, delta P f s d c * delta P f t d c) =
      ∑ x, P.K s x * ∑ z, P.K (s+d) z * delta P f t d (f z - f x) := by
    conv_lhs => enter [2,c,1]; unfold delta score
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [sum_eq_single (f z - f x)]
    · rw [ite_eq_left (by abel)]
      ring
    · intro c _ hc
      rw [ite_eq_right (fun h => hc (by rw [h]; abel)), mul_zero, zero_mul]
    · simp
  rw [he]
  unfold two delta score
  apply sum_congr rfl
  intro x _
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro w _
  have heq : f w = f y + (f z - f x) ↔ f w - f z = f y - f x := by
    rw [sub_eq_iff_eq_add]
    rw [show f y + (f z - f x) = f y - f x + f z by abel]
  simp only [heq]
  split <;> ring

theorem gap_le (hr : Reference R) (s t d : G) :
    gap P f d s t ≤ miss P f R s t + miss P f R (s+d) (t+d) := by
  let A := fun x y => R (t-s) (f y - f x)
  let C := fun x y z w => if f w - f z = f y - f x then (1:ℝ) else 0
  have h1 : two P (s+d) (t+d) A ≤ 1 := by
    simpa only [add_sub_add_right_eq_sub] using (report_bound P f hr (s+d) (t+d)).2
  have h2 : two P s t A + two P (s+d) (t+d) A ≤
      1 + two P s t (fun x y => two P (s+d) (t+d) (C x y)) := by
    apply combine_two P s t h1
    intro x y
    rw [add_comm]
    apply combine_two P (s+d) (t+d) (hr.bound _ _)
    intro z w
    unfold C A
    split
    · exact add_le_add (hr.bound _ _) (hr.bound _ _)
    next h => rw [add_zero]; exact hr.disjoint _ _ _ h
  rw [gap, collision, miss, miss, add_sub_add_right_eq_sub]
  unfold A C at h2
  linarith only [h2]

end Reference

theorem shift_gap {R : G → G → ℝ} (hr : Reference R) (h : Hyp g a L p σ d) :
    pairAvg g (gap P f d) ≤ 2 * pairAvg g (miss P f R) + 2 * σ / a^2 := by
  have htest (s t : G) : |miss P f R s t| ≤ 1 := by
    obtain ⟨hl,hu⟩ := report_bound P f hr s t
    rw [miss, abs_of_nonneg (sub_nonneg.mpr hu)]
    exact sub_le_self _ hl
  have hv := (abs_le.mp (h.pair_tv _ htest)).1
  calc
    _ ≤ pairAvg g (miss P f R) + pairAvg g (fun s t => miss P f R (s+d) (t+d)) := by
      unfold pairAvg
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ h.energy_pos.le
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro s _
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro t _
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (gap_le P f hr s t d)
        (mul_nonneg (mul_nonneg (h.nn _) (h.nn _)) (h.q_nn _))
    _ ≤ _ := by linarith only [hv]

/-- An averaged failure probability for the original conditioned
quadruple suffices for all shift directions simultaneously. -/
theorem from_reference {B : Finset G} (hB : B.Nonempty)
    (hh : ∀ d ∈ B, Hyp g a L p σ d) (hσ : σ ≤ (1/2^100)*a^2)
    {Z : X → ℝ} (hn : Normal P g Z)
    {R : G → G → ℝ} (hr : Reference R)
    (hm : pairAvg g (miss P f R) ≤ 1/2^100) :
    ∃ (ψ : G → G) (D : Finset G) (W : Finset X), Dense B D ∧ Freiman D ψ ∧
      a^2*L*p/4 ≤ ∑ y ∈ W, Z y ∧ ∀ y ∈ W, Dense B (good P f D ψ y) := by
  have ha := (hh _ hB.choose_spec).ha
  have ht : 2*σ/a^2 ≤ 2/2^100 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hσ]
  have ht' : 4*σ/a^2 ≤ 1/1024 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hσ, sq_nonneg a]
  apply from_pairs P f hB hh ht' hn
  intro d hd
  exact (shift_gap P f hr (hh d hd)).trans (by linarith only [hm,ht])

#print axioms collision
#print axioms shift_gap
#print axioms from_reference

end Scales.Upper.PairSelection
