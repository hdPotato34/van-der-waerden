import LocalAffine

/-!
# Common increments and strict majority fibres

A small error for each shift and stability under translating the
starting law suffice. On each of the two paths, first choose a valid
edge whose endpoint has a strict majority for the second edge.
The final fibre is common, so both majorities have the same value.
-/

noncomputable section
namespace Scales.Upper.CommonIncrements
open Finset LocalAffine
open scoped Classical

variable {G X : Type} [AddCommGroup G] [DecidableEq G] [Fintype X]
    {T : X → G} (P : Fibres T)

def avg (μ h : X → ℝ) := ∑ y, μ y * h y

def move (d : G) (h : X → ℝ) (y : X) : ℝ := ∑ z, P.K (T y+d) z * h z

def err (f : X → G) (ψ : G → G) (d : G) (y : X) : ℝ :=
  1 - score P f (T y+d) (f y + ψ d)

variable (f : X → G) (ψ : G → G)

theorem err_bounds (d : G) (y : X) : 0 ≤ err P f ψ d y ∧ err P f ψ d y ≤ 1 := by
  obtain ⟨hl, hu⟩ := score_bounds P f (T y+d) (f y + ψ d)
  exact ⟨sub_nonneg.mpr hu, sub_le_self _ hl⟩

structure Law (μ : X → ℝ) : Prop where
  nn : ∀ y, 0 ≤ μ y
  unit : ∑ y, μ y = 1

structure Stable (P : Fibres T) (ψ : G → G) (f : X → G) (μ : X → ℝ) (D : Finset G) : Prop where
  law : Law μ
  edge : ∀ d ∈ D, avg μ (err P f ψ d) ≤ 1/1024
  tv : ∀ d ∈ D, ∀ h : X → ℝ, (∀ y, 0 ≤ h y ∧ h y ≤ 1) →
    avg μ (move P d h) ≤ avg μ h + 1/1024

def cost (a b : G) (y : X) :=
  err P f ψ a y + 2 * move P a (err P f ψ b) y

theorem path (a b : G) (y : X) (h : cost P f ψ a b y < 1) :
    1/2 < score P f (T y + (a+b)) (f y + (ψ a + ψ b)) := by
  by_contra hn
  have he : score P f (T y+a) (f y + ψ a) ≤ 2 * move P a (err P f ψ b) y := by
    unfold score move
    rw [mul_sum]
    apply sum_le_sum
    intro z _
    split
    next hz =>
      by_cases hk : P.K (T y+a) z = 0
      · simp [hk]
      have hh : 1/2 ≤ err P f ψ b z := by
        rw [err, P.supp _ _ hk, hz, add_assoc, add_assoc]
        linarith
      linarith [mul_le_mul_of_nonneg_left hh (P.nn (T y+a) z)]
    next =>
      exact mul_nonneg (by norm_num) (mul_nonneg (P.nn _ _) (err_bounds _ _ _ _ _).1)
  unfold cost err at h
  unfold err at he
  linarith

variable {P ψ f} {μ : X → ℝ} {D : Finset G}

theorem Stable.cost_bound (hs : Stable P ψ f μ D) {a b : G} (ha : a ∈ D) (hb : b ∈ D) :
    avg μ (cost P f ψ a b) ≤ 5/1024 := by
  have he : avg μ (cost P f ψ a b) = avg μ (err P f ψ a) +
      2 * avg μ (move P a (err P f ψ b)) := by
    simp only [avg, cost, mul_add, sum_add_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro y _
    ring
  rw [he]
  linarith only [hs.edge a ha, hs.edge b hb, hs.tv a ha _ (err_bounds P f ψ b)]

theorem Stable.freiman (hs : Stable P ψ f μ D) : Freiman D ψ := by
  intro a ha b hb c hc d hd hab
  have hex : ∃ y, cost P f ψ a b y + cost P f ψ c d y < 1 := by
    by_contra! h
    have hle : 1 ≤ avg μ (cost P f ψ a b) + avg μ (cost P f ψ c d) := by
      unfold avg
      rw [← sum_add_distrib, ← hs.law.unit]
      apply sum_le_sum
      intro y _
      rw [← mul_add]
      exact le_mul_of_one_le_right (hs.law.nn y) (h y)
    linarith only [hle, hs.cost_bound ha hb, hs.cost_bound hc hd]
  obtain ⟨y, hy⟩ := hex
  have hn (i j : G) : 0 ≤ cost P f ψ i j y := by
    apply add_nonneg (err_bounds _ _ _ _ _).1
    exact mul_nonneg (by norm_num) (sum_nonneg fun z _ =>
      mul_nonneg (P.nn _ _) (err_bounds _ _ _ _ _).1)
  have h1 := path P f ψ a b y (by linarith [hn c d])
  have h2 := path P f ψ c d y (by linarith [hn a b])
  rw [hab] at h1
  exact add_left_cancel (majority P f h1 h2)

/-- A point has at most twice its total edge failure in lost good
directions, in addition to those excluded from D. -/
theorem missing (P : Fibres T) (f : X → G) (ψ : G → G) (y : X) {B : Finset G}
    (hd : D ⊆ B) :
    ((B \ good P f D ψ y).card : ℝ) ≤
      ((B \ D).card : ℝ) + 2 * ∑ d ∈ D, err P f ψ d y := by
  have hs : good P f D ψ y ⊆ D := filter_subset _ _
  have hcard : (B \ good P f D ψ y).card = (B \ D).card + (D \ good P f D ψ y).card := by
    rw [card_sdiff_of_subset (hs.trans hd), card_sdiff_of_subset hd, card_sdiff_of_subset hs]
    have ha := card_le_card hd
    have hb := card_le_card hs
    omega
  rw [hcard, Nat.cast_add]
  apply add_le_add le_rfl
  calc
    _ = ∑ _d ∈ D \ good P f D ψ y, (1:ℝ) := by simp
    _ ≤ ∑ d ∈ D \ good P f D ψ y, 2 * err P f ψ d y := by
      apply sum_le_sum
      intro d h
      obtain ⟨h1,h2⟩ := mem_sdiff.mp h
      have hn : ¬ 1/2 < score P f (T y+d) (f y + ψ d) :=
        fun hh => h2 (mem_filter.mpr ⟨h1,hh⟩)
      rw [err]
      linarith
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun d _ _ => mul_nonneg (by norm_num) (err_bounds _ _ _ _ _).1)

theorem Stable.missing_avg (hs : Stable P ψ f μ D) {B : Finset G}
    (hd : D ⊆ B) (hcard : 32 * (B \ D).card ≤ B.card) :
    avg μ (fun y => ((B \ good P f D ψ y).card : ℝ)) ≤ B.card / 16 := by
  have he : (∑ y, μ y * ∑ d ∈ D, err P f ψ d y) ≤ (D.card:ℝ)/1024 := by
    simp only [mul_sum]
    rw [sum_comm]
    apply le_trans (sum_le_sum (fun d hd => hs.edge d hd))
    simp [nsmul_eq_mul, div_eq_mul_inv]
  calc
    _ ≤ ∑ y, μ y * (((B \ D).card : ℝ) + 2 * ∑ d ∈ D, err P f ψ d y) :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (missing P f ψ y hd) (hs.law.nn y)
    _ = ((B \ D).card : ℝ) + 2 * (∑ y, μ y * ∑ d ∈ D, err P f ψ d y) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hs.law.unit, one_mul]
      rw [mul_sum]
      congr 1
      apply sum_congr rfl
      intro y _
      ring
    _ ≤ _ := by
      have h1 : 32 * ((B \ D).card : ℝ) ≤ B.card := by exact_mod_cast hcard
      have h2 : (D.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card hd
      linarith only [h1,h2,he,Nat.cast_nonneg (α:=ℝ) B.card]

theorem Stable.many (hs : Stable P ψ f μ D) {B : Finset G}
    (hB : B.Nonempty) (hd : D ⊆ B) (hcard : 32 * (B \ D).card ≤ B.card) :
    ∃ W : Finset X, 1/2 ≤ ∑ y ∈ W, μ y ∧ ∀ y ∈ W, Dense B (good P f D ψ y) := by
  let k := fun y => (B \ good P f D ψ y).card
  let W := univ.filter (fun y => 8*k y ≤ B.card)
  refine ⟨W,?_,fun y hy => ⟨(filter_subset _ _).trans hd,(mem_filter.mp hy).2⟩⟩
  have he : (B.card:ℝ) ≤ B.card * (∑ y ∈ W, μ y) + 8 * avg μ (fun y => (k y:ℝ)) := by
    unfold W avg
    rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ y, (B.card:ℝ) * μ y := by rw [← mul_sum, hs.law.unit, mul_one]
      _ ≤ _ := by
        apply sum_le_sum
        intro y _
        have hn := hs.law.nn y
        split
        · exact le_add_of_nonneg_right (by positivity)
        next h =>
          have hk : (B.card:ℝ) ≤ 8 * k y := by exact_mod_cast (le_of_not_ge h)
          linarith only [mul_le_mul_of_nonneg_right hk hn]
  have hp : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hB
  apply le_of_mul_le_mul_left _ hp
  have hm : avg μ (fun y => (k y:ℝ)) ≤ B.card / 16 := hs.missing_avg hd hcard
  linarith only [he,hm]

theorem Stable.heavy (hs : Stable P ψ f μ D) {B : Finset G}
    (hB : B.Nonempty) (hd : D ⊆ B) (hcard : 32 * (B \ D).card ≤ B.card)
    (Z : X → ℝ) {M : ℝ} (hM : 0 ≤ M) (hz : ∀ y, M * μ y ≤ 2 * Z y) :
    ∃ W : Finset X, M/4 ≤ ∑ y ∈ W, Z y ∧ ∀ y ∈ W, Dense B (good P f D ψ y) := by
  obtain ⟨W,hw,hgood⟩ := hs.many hB hd hcard
  refine ⟨W,?_,hgood⟩
  have hh := sum_le_sum (s := W) (fun y _ => hz y)
  rw [← mul_sum, ← mul_sum] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hw hM]

/- Test the original weighted marginal against arbitrary functions
on the full fibres, rather than only their projected positions. -/
section Marginal
omit [DecidableEq G]
open Bohr
variable [Fintype G] {g : G → ℝ} {a L p σ : ℝ} {x : G} {Z : X → ℝ}

def μAt (g : G → ℝ) (T : X → G) (Z : X → ℝ) (x : G) (y : X) :=
  Z y * q g (T y - x) / mass g x

structure Normal (P : Fibres T) (g : G → ℝ) (Z : X → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ Z z
  weight : ∀ z, g (T z) * P.K (T z) z = Z z
  full : ∀ s, g s ≠ 0 → ∑ z, P.K s z = 1

omit [Fintype G] [AddCommGroup G] in
theorem Normal.cond (_hn : Normal P g Z) (s : G) (h : X → ℝ)
    (hh : ∀ y, 0 ≤ h y ∧ h y ≤ 1) : |∑ z, P.K s z * h z| ≤ 1 := by
  rw [abs_of_nonneg (sum_nonneg fun z _ => mul_nonneg (P.nn _ _) (hh z).1)]
  exact (sum_le_sum fun z _ => mul_le_of_le_one_right (P.nn s z) (hh z).2).trans (P.unit s)

theorem Normal.eq (hn : Normal P g Z) (x : G) (h : X → ℝ) :
    avg (μAt g T Z x) h = marginalAvg g x (fun s => ∑ y, P.K s y * h y) := by
  unfold avg μAt marginalAvg
  simp only [mul_sum]
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single (T y)]
  · rw [← hn.weight y]
    ring
  · intro s _ hs
    have hk : P.K s y = 0 := Classical.byContradiction fun h' => hs (P.supp s y h').symm
    rw [hk, zero_mul, mul_zero]
  · simp

theorem Normal.prob (hn : Normal P g Z) {d : G} (h : Hyp g a L p σ d)
    (hx : a^3*L^3*p^2/2 ≤ mass g x) : Law (μAt g T Z x) := by
  refine ⟨fun y => div_nonneg (mul_nonneg (hn.nonneg y) (h.q_nn _)) (h.mass_pos hx).le, ?_⟩
  have he := hn.eq x (fun _ => 1)
  simp only [avg, mul_one] at he
  rw [he, ← h.marginal_unit hx]
  unfold marginalAvg
  congr 1
  apply sum_congr rfl
  intro s _
  by_cases hs : g s = 0
  · simp [hs]
  · simp only [hn.full s hs]

theorem Normal.bound (hn : Normal P g Z) {d : G} (h : Hyp g a L p σ d)
    (hx : a^3*L^3*p^2/2 ≤ mass g x) (y : X) :
    a^2*L*p * μAt g T Z x y ≤ 2 * Z y := by
  have ha := h.ha
  have hL := h.hL
  have hp := h.hp
  unfold μAt
  rw [← mul_div_assoc, div_le_iff₀ (h.mass_pos hx)]
  have hz := hn.nonneg y
  calc
    _ ≤ a^2*L*p * (Z y * (a*L^2*p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.q_le _) hz) (by positivity)
    _ = 2 * Z y * (a^3*L^3*p^2/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)

theorem Normal.tv (hn : Normal P g Z) {d : G} (h : Hyp g a L p σ d)
    (hx : a^3*L^3*p^2/2 ≤ mass g x)
    (u : X → ℝ) (hu : ∀ y, 0 ≤ u y ∧ u y ≤ 1) :
    avg (μAt g T Z x) (move P d u) ≤ avg (μAt g T Z x) u + 4*σ/a^2 := by
  let k := fun s => ∑ z, P.K s z * u z
  have he : avg (μAt g T Z x) (move P d u) = marginalAvg g x (fun s => k (s+d)) := by
    rw [hn.eq x]
    unfold marginalAvg
    congr 1
    apply sum_congr rfl
    intro s _
    by_cases hs : g s = 0
    · simp [hs]
    · congr 1
      calc
        _ = ∑ y, P.K s y * k (s+d) := by
          apply sum_congr rfl
          intro y _
          by_cases hk : P.K s y = 0
          · rw [hk, zero_mul, zero_mul]
          · rw [move, P.supp s y hk]
        _ = _ := by rw [← sum_mul, hn.full s hs, one_mul]
  rw [he, hn.eq x]
  have hle := (abs_le.mp (h.marginal_tv hx k (fun s => hn.cond s u hu))).1
  unfold k at *
  linarith only [hle]

end Marginal

omit [AddCommGroup G] in
/-- Markov selection with slack in the two dyadic thresholds. -/
theorem select {B : Finset G} (e : G → ℝ) (he : ∀ d, 0 ≤ e d)
    (hm : ∑ d ∈ B, e d ≤ B.card / 32768) :
    ∃ D : Finset G, D ⊆ B ∧ 32 * (B \ D).card ≤ B.card ∧ ∀ d ∈ D, e d ≤ 1/1024 := by
  let D := B.filter fun d => e d ≤ 1/1024
  refine ⟨D,filter_subset _ _,?_,fun d hd => (mem_filter.mp hd).2⟩
  have hh : ((B \ D).card : ℝ) * (1/1024) ≤ B.card / 32768 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans _ ((sum_le_sum_of_subset_of_nonneg (show B \ D ⊆ B from sdiff_subset)
      (fun d _ _ => he d)).trans hm)
    apply sum_le_sum
    intro d hd
    obtain ⟨hd₁,hd₂⟩ := mem_sdiff.mp hd
    exact le_of_not_ge (fun h => hd₂ (mem_filter.mpr ⟨hd₁,h⟩))
  exact_mod_cast (show 32 *((B \ D).card:ℝ) ≤ B.card by linarith)

open Bohr

/-- From a prescribed projected position and small mean shift failure,
obtain the Freiman increments and a heavy set of good points. -/
theorem from_marginal [Fintype G] {B : Finset G} (hB : B.Nonempty) {g : G → ℝ}
    {a L p σ : ℝ} (hh : ∀ d ∈ B, Hyp g a L p σ d) (hσ : 4*σ/a^2 ≤ 1/1024)
    {x : G} (hx : a^3*L^3*p^2/2 ≤ mass g x)
    {Z : X → ℝ} (hn : Normal P g Z)
    (hm : ∑ d ∈ B, avg (μAt g T Z x) (err P f ψ d) ≤ B.card / 32768) :
    ∃ (D : Finset G) (W : Finset X), Dense B D ∧ Freiman D ψ ∧
      a^2*L*p/4 ≤ ∑ y ∈ W, Z y ∧ ∀ y ∈ W, Dense B (good P f D ψ y) := by
  obtain ⟨d,hd⟩ := hB
  have h := hh d hd
  have hu := hn.prob h hx
  have hnn (d : G) : 0 ≤ avg (μAt g T Z x) (err P f ψ d) :=
    sum_nonneg fun y _ => mul_nonneg (hu.nn y) (err_bounds _ _ _ _ _).1
  obtain ⟨D, hD, hcard, hedge⟩ := select _ hnn hm
  have hs : Stable P ψ f (μAt g T Z x) D :=
    ⟨hu,hedge,fun d hd u h₁ =>
      (hn.tv (hh d (hD hd)) hx u h₁).trans (add_le_add le_rfl hσ)⟩
  have hnonneg := mul_nonneg (mul_nonneg (sq_nonneg a) h.hL.le) h.hp.le
  obtain ⟨W,hw,hgood⟩ := hs.heavy ⟨d,hd⟩ hD hcard Z hnonneg (hn.bound h hx)
  exact ⟨D,W,⟨hD,by omega⟩,hs.freiman,hw,hgood⟩

#print axioms Stable.freiman
#print axioms Stable.heavy
#print axioms Normal.tv
#print axioms from_marginal

end Scales.Upper.CommonIncrements
