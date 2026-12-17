import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Fourier gain and finite amplification in the selection argument. -/
namespace Scales.Upper.Selection
noncomputable section
open Finset
open scoped Classical

/-- The adjacent ratio is bounded below by Bernoulli's inequality. -/
theorem quarter (m : ℕ) (hm : 2 ≤ m) : 1/4 ≤ (1 - 1/(m : ℝ))^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h : (2:ℝ) ≤ m := by exact_mod_cast hm
    have hp : (0:ℝ) < m := by linarith
    have hq : (0:ℝ) < (m:ℝ)^2 - 1 := by nlinarith
    have he : 1 - 1/((m:ℝ)+1) =
        (1 - 1/(m:ℝ)) * (1 + 1/((m:ℝ)^2 - 1)) := by
      field_simp
      ring
    have h1 : 0 ≤ 1 - 1/(m:ℝ) := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
    have h2 : 0 ≤ 1 - 1/((m:ℝ)+1) :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    have h3 : 1 ≤ (1 + 1/((m:ℝ)^2 - 1))^m * (1 - 1/((m:ℝ)+1)) := by
      have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/((m:ℝ)^2 - 1) by
        linarith [one_div_pos.mpr hq]) m
      apply le_trans _ (mul_le_mul_of_nonneg_right hb h2)
      field_simp
      nlinarith
    rw [Nat.cast_succ, pow_succ, he, mul_pow, mul_assoc, ← he]
    exact ih.trans (le_mul_of_one_le_right (pow_nonneg h1 _) h3)

/-- Strictly short signed frequencies in the Fejér kernel. -/
abbrev Freq (m : ℕ) := ↥(Ioo (-(m : ℤ)) (m : ℤ))

variable {m : ℕ}

def weight (x : Freq m) : ℝ := (1 / (m:ℝ)) * (1 - |(x.val : ℝ)| / m)

def opposite (x : Freq m) : Freq m :=
  ⟨-x.val, mem_Ioo.mpr (by obtain ⟨_,_⟩ := mem_Ioo.mp x.property; omega)⟩

def origin (hm : 2 ≤ m) : Fin m → Freq m :=
  fun _ => ⟨0, mem_Ioo.mpr (by omega)⟩

def term (a : Fin m → Freq m) : ℝ := ∏ i, weight (a i)

def contribution (R : (Fin m → Freq m) → Prop) : ℝ :=
  ∑ a, if R a then term a else 0

theorem weight_nonneg (x : Freq m) : 0 ≤ weight x := by
  have h : |x.val| < m := abs_lt.mpr (mem_Ioo.mp x.property)
  have hx : |(x.val : ℝ)| < m := by exact_mod_cast h
  have hp : (0 : ℝ) < m := (abs_nonneg _).trans_lt hx
  exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hp).mpr hx.le))

theorem zero_term (hm : 2 ≤ m) : term (origin hm) = (1/(m:ℝ))^m := by
  simp [term, weight, origin]

theorem signed_term (a : Fin m → Freq m) (ha : ∀ i, |(a i).val| = 1) :
    term a = (1/(m:ℝ))^m * (1 - 1/(m:ℝ))^m := by
  have h (i) : |((a i).val : ℝ)| = 1 := by exact_mod_cast ha i
  simp [term, weight, h, mul_pow]

/-- On a generic failing arrangement, only the zero frequency vector survives. -/
theorem baseline (hm : 2 ≤ m) {R : (Fin m → Freq m) → Prop}
    (hR : ∀ a, R a ↔ a = origin hm) : contribution R = (1/(m:ℝ))^m := by
  simp [contribution, hR, zero_term hm]

/-- For a respected arrangement the zero vector and two opposite sign
vectors alone give the full gain. Other relations can only help. -/
theorem gain (hm : 2 ≤ m) {R : (Fin m → Freq m) → Prop}
    (a : Fin m → Freq m) (ha : ∀ i, |(a i).val| = 1)
    (h₀ : R (origin hm)) (h₁ : R a) (h₂ : R (opposite ∘ a)) :
    3/2 * (1/(m:ℝ))^m ≤ contribution R := by
  let i : Fin m := ⟨0,by omega⟩
  have hn : (a i).val ≠ 0 := fun h => by simpa [h] using ha i
  have hz : origin hm ≠ a := fun h => hn (congrArg Subtype.val (congrFun h i)).symm
  have hz' : origin hm ≠ opposite ∘ a := by
    intro h
    have he : 0 = -(a i).val := congrArg Subtype.val (congrFun h i)
    omega
  have he : a ≠ opposite ∘ a := by
    intro h
    have he' : (a i).val = -(a i).val := congrArg Subtype.val (congrFun h i)
    omega
  have hneg (j) : |((opposite ∘ a) j).val| = 1 := by
    simpa [opposite] using ha j
  unfold contribution
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (subset_univ ({origin hm, a, opposite ∘ a} : Finset (Fin m → Freq m))) ?_)
  · rw [sum_insert (by simp [hz,hz']), sum_insert (by simp [he]), sum_singleton,
      ite_eq_left h₀, ite_eq_left h₁, ite_eq_left h₂, zero_term, signed_term a ha, signed_term _ hneg]
    linarith only [mul_le_mul_of_nonneg_left (quarter m hm)
      (show 0 ≤ (1/(m:ℝ))^m by positivity)]
  · intro v _ _
    split
    · exact prod_nonneg (fun _ _ => weight_nonneg _)
    · exact le_rfl

section Amplification

variable {Ω α : Type*} [Fintype Ω]
variable (w : Ω → ℝ) (keep : Ω → α → Prop)

/-- Probability that every vertex of one arrangement survives one trial. -/
def probability (a : α) : ℝ := ∑ s, if keep s a then w s else 0

def surviving {u : ℕ} (S : Finset α) (s : Fin u → Ω) : ℝ :=
  ((S.filter (fun a => ∀ i, keep (s i) a)).card : ℝ)

def trials {u : ℕ} (s : Fin u → Ω) : ℝ := ∏ i, w (s i)

theorem trials_sum (hw : ∑ s, w s = 1) (u : ℕ) :
    ∑ s : Fin u → Ω, trials w s = 1 := by
  unfold trials
  rw [← Fintype.sum_pow, hw, one_pow]

theorem expectation (S : Finset α) (u : ℕ) :
    ∑ s : Fin u → Ω, trials w s * surviving keep S s =
    ∑ a ∈ S, probability w keep a ^ u := by
  simp only [surviving, natCast_card_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  unfold probability
  rw [Fintype.sum_pow]
  apply sum_congr rfl
  intro s _
  by_cases h : ∀ i, keep (s i) a
  · simp [h, trials]
  · rw [ite_eq_right h, mul_zero]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

theorem probability_nonneg (hw : ∀ s, 0 ≤ w s) (a : α) :
    0 ≤ probability w keep a :=
  sum_nonneg fun s _ => by split <;> simp [hw]

omit [Fintype Ω] in
theorem surviving_le {u : ℕ} (S : Finset α) (s : Fin u → Ω) :
    surviving keep S s ≤ S.card := by
  unfold surviving
  exact_mod_cast card_filter_le _ _

/-- Uniform sampling is a special case. The exceptional failing
arrangements are charged in full, no matter how they correlate with
the other events in a trial. -/
theorem amplify (hw : ∀ s, 0 ≤ w s) (ht : ∑ s, w s = 1)
    (G B E : Finset α) (u : ℕ) {N ρ η a : ℝ}
    (hN : 0 < N) (hη : 0 < η) (hη' : η ≤ 1)
    (ha : 0 < a)
    (hg : ρ*N ≤ G.card) (hb : (B.card : ℝ) ≤ N)
    (he : (E.card : ℝ) ≤ a^u*N)
    (hgood : ∀ x ∈ G, 3/2 * a ≤ probability w keep x)
    (hbad : ∀ x ∈ B, probability w keep x ≤ a)
    (hu : 4 ≤ η * ρ * (3/2)^u) :
    ∃ s : Fin u → Ω, a^u * N ≤ surviving keep G s ∧
      surviving keep B s + surviving keep E s ≤ η * surviving keep G s := by
  let X := surviving keep (u := u) G
  let Y := surviving keep (u := u) B
  have hX : 4 * (a^u*N) ≤ η * ∑ s, trials w s * X s := by
    unfold X
    rw [expectation]
    calc
      _ ≤ (η * ρ * (3/2)^u) * (a^u*N) :=
        mul_le_mul_of_nonneg_right hu (by positivity)
      _ = η * ((ρ*N)*(3/2*a)^u) := by rw [mul_pow]; ring
      _ ≤ η * ((G.card:ℝ)*(3/2*a)^u) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg (by positivity)) hη.le
      _ = η * (∑ _ ∈ G, (3/2*a)^u) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum (fun x hx => pow_le_pow_left₀ (by positivity) (hgood x hx) u)) hη.le
  have hY : ∑ s, trials w s * Y s ≤ a^u*N := by
    unfold Y
    rw [expectation]
    calc
      _ ≤ ∑ _ ∈ B, a^u := sum_le_sum fun x hx =>
        pow_le_pow_left₀ (probability_nonneg w keep hw x) (hbad x hx) u
      _ = a^u*(B.card:ℝ) := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have hex : ∃ s : Fin u → Ω, 2*(a^u*N) < η * X s - Y s := by
    by_contra! hn
    have h := sum_le_sum (s := univ) fun s _ =>
      mul_le_mul_of_nonneg_left (hn s)
        (show 0 ≤ trials w s from prod_nonneg (fun i _ => hw _))
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, trials_sum w ht, one_mul,
      mul_left_comm (trials w _) η, ← mul_sum] at h
    linarith only [h, hX, hY, show 0 < a^u*N by positivity]
  obtain ⟨s,hs⟩ := hex
  have hx : 0 ≤ X s := Nat.cast_nonneg _
  have hy : 0 ≤ Y s := Nat.cast_nonneg _
  have hp : 0 < a^u*N := by positivity
  refine ⟨s, ?_, ?_⟩
  · change _ ≤ X s
    linarith only [hs, hy, hp, mul_le_mul_of_nonneg_right hη' hx]
  · change Y s + _ ≤ η * X s
    linarith only [hs, hp, (surviving_le keep E s).trans he]

end Amplification

/-- The signed frequency arising from one ordered pair of slots. -/
def gap (ij : Fin m × Fin m) : Freq m :=
  ⟨(ij.1.val : ℤ) - ij.2.val, mem_Ioo.mpr (by omega)⟩

private def gapEquiv (a : Freq m) :
    {ij : Fin m × Fin m // gap ij = a} ≃ Fin (m - a.val.natAbs) where
  toFun ij := ⟨min ij.val.1.val ij.val.2.val, by
    have h : (ij.val.1.val : ℤ) - ij.val.2.val = a.val :=
      congrArg Subtype.val ij.property
    omega⟩
  invFun i :=
    ⟨(⟨i.val + a.val.toNat, by omega⟩, ⟨i.val + (-a.val).toNat, by omega⟩),
      Subtype.ext (by simp only [gap]; omega)⟩
  left_inv ij := by
    have h : (ij.val.1.val : ℤ) - ij.val.2.val = a.val :=
      congrArg Subtype.val ij.property
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv i := by
    apply Fin.ext
    dsimp
    omega

/-- Grouping the normalized double sum by the difference of the two
indices yields the triangular weights, including both signs. -/
theorem fejer {K : Type*} [Field K] (ι : ℝ →+* K) (f : Freq m → K) :
    ι ((1/(m:ℝ))^2) * (∑ ij : Fin m × Fin m, f (gap ij)) =
      ∑ a, ι (weight a) * f a := by
  rw [← Fintype.sum_fiberwise' gap f, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_const, card_univ, Fintype.card_congr (gapEquiv a), Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, ← map_natCast ι, ← map_mul]
  have h : |a.val| < m := abs_lt.mpr (mem_Ioo.mp a.property)
  rw [← Int.natCast_natAbs] at h
  have hm : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have he : (1/(m:ℝ))^2 * ((m-a.val.natAbs : ℕ) : ℝ) = weight a := by
    unfold weight
    rw [Nat.cast_sub (by omega), Nat.cast_natAbs, Int.cast_abs]
    field_simp
  rw [he]

/-- Two normalized sums with opposite phases expand into the Fejér
series. In the complex case the second sum is the conjugate of the first. -/
theorem fejer_product {K : Type*} [Field K] (ι : ℝ →+* K) (f : Freq m → K)
    (u v : Fin m → K) (h : ∀ i j, u i * v j = f (gap (i,j))) :
    (ι (1/(m:ℝ)) * ∑ i, u i) * (ι (1/(m:ℝ)) * ∑ j, v j) =
      ∑ a, ι (weight a) * f a := by
  rw [← fejer ι f, map_pow, sq, mul_mul_mul_comm, sum_mul_sum, Fintype.sum_prod_type]
  simp only [h]

section Fourier

variable {Ω K : Type*} [Fintype Ω] [AddCommGroup Ω] [Field K]

/-- Orthogonality over the group of all trial parameters. -/
theorem orthogonality (f : Ω → K) (hf : ∀ x y, f (x+y) = f x * f y) :
    ∑ x, f x = if ∀ x, f x = 1 then (Fintype.card Ω : K) else 0 := by
  split
  · rename_i h
    simp [h]
  · rename_i h
    obtain ⟨y,hy⟩ := not_forall.mp h
    have he : (∑ x, f x) * f y = ∑ x, f x := by
      rw [sum_mul]
      simp_rw [← hf]
      exact Equiv.sum_comp (Equiv.addRight y) f
    exact (mul_eq_zero.mp (show (∑ x, f x) * (f y - 1) = 0 by
      rw [mul_sub, he, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr hy)

/-- A relation is precisely a choice of frequencies whose joint character
is trivial. Both the monomial and the function-value tests enter here. -/
def relation (χ : Ω → Fin m → Freq m → K) (a : Fin m → Freq m) : Prop :=
  ∀ z, ∏ i, χ z i (a i) = 1

/-- Expand every slot, interchange the sums, and use orthogonality.
The coefficient field can be any field containing the reals. -/
theorem fourier_average (ι : ℝ →+* K) (p : Ω → Fin m → ℝ)
    (χ : Ω → Fin m → Freq m → K)
    (hχ : ∀ z t i a, χ (z+t) i a = χ z i a * χ t i a)
    (hp : ∀ z i, ι (p z i) = ∑ a, ι (weight a) * χ z i a) :
    (∑ z, ∏ i, p z i) / Fintype.card Ω = contribution (relation χ) := by
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_eq_iff hc.ne']
  have hi : Function.Injective ι := by
    intro a b h
    by_contra hn
    have he := map_mul ι (a-b) (a-b)⁻¹
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr hn), map_one, map_sub, h, sub_self,
      zero_mul] at he
    exact one_ne_zero he
  apply hi
  rw [map_mul, map_natCast, map_sum]
  simp only [map_prod, hp, Fintype.prod_sum, prod_mul_distrib]
  rw [sum_comm]
  unfold contribution
  rw [map_sum, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [← mul_sum, orthogonality (fun z => ∏ i, χ z i (a i))
    (fun z t => by simp only [hχ, prod_mul_distrib])]
  by_cases ha : ∀ z, ∏ i, χ z i (a i) = 1 <;> simp [relation, ha, term]

end Fourier

section Repetitions

variable {V : Type*} [DecidableEq V]

/-- Repeated slots use the same Bernoulli decision. Their contribution
is at least the product obtained from independent slot decisions. -/
theorem repeated_slots (v : Fin m → V) (p : V → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    (∏ i, p (v i)) ≤ ∏ x ∈ univ.image v, p x := by
  suffices ∀ s : Finset (Fin m), (∏ i ∈ s, p (v i)) ≤ ∏ x ∈ s.image v, p x from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, image_insert]
    apply (mul_le_mul_of_nonneg_left ih (hp _).1).trans
    by_cases h : v i ∈ s.image v
    · rw [insert_eq_of_mem h]
      exact mul_le_of_le_one_left (prod_nonneg fun x _ => (hp x).1) (hp _).2
    · rw [prod_insert h]

end Repetitions

section Sampling

variable {Ω V : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]

def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def mass (p : Ω → V → ℝ) (s : Ω × (V → Bool)) : ℝ :=
  (∏ x, coin (p s.1 x) (s.2 x)) / Fintype.card Ω

def contains (s : Ω × (V → Bool)) (v : Fin m → V) : Prop :=
  ∀ x ∈ univ.image v, s.2 x = true

omit [DecidableEq V] in
theorem mass_nonneg {p : Ω → V → ℝ} (hp : ∀ z x, 0 ≤ p z x ∧ p z x ≤ 1)
    (s : Ω × (V → Bool)) : 0 ≤ mass p s := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply prod_nonneg
  intro x _
  unfold coin
  split
  · exact (hp _ _).1
  · exact sub_nonneg.mpr (hp _ _).2

private theorem conditional (p : V → ℝ) (S : Finset V) :
    (∑ f : V → Bool, if ∀ x ∈ S, f x = true then ∏ x, coin (p x) (f x) else 0) =
      ∏ x ∈ S, p x := by
  let g : V → Bool → ℝ := fun x b =>
    if x ∈ S → b = true then coin (p x) b else 0
  have h (x : V) : ∑ b, g x b = if x ∈ S then p x else 1 := by
    by_cases hx : x ∈ S <;> simp [g, coin, hx]
  rw [← Fintype.prod_ite_mem, ← show (∏ x, ∑ b, g x b) = _ from
    prod_congr rfl (fun x _ => h x), Fintype.prod_sum]
  apply sum_congr rfl
  intro f _
  by_cases hf : ∀ x ∈ S, f x = true
  · rw [ite_eq_left hf]
    exact prod_congr rfl (fun x _ => (ite_eq_left (hf x)).symm)
  · rw [ite_eq_right hf]
    obtain ⟨x,hx'⟩ := not_forall.mp hf
    obtain ⟨hx,hf⟩ := not_imp.mp hx'
    exact (prod_eq_zero (mem_univ x) (by simp [g,hx,hf])).symm

private lemma sum_div {β : Type*} (s : Finset β) (f : β → ℝ) (b : ℝ) :
    (∑ x ∈ s, f x) / b = ∑ x ∈ s, f x / b := by
  simp only [div_eq_mul_inv, sum_mul]

theorem mass_sum [Nonempty Ω] (p : Ω → V → ℝ) : ∑ s, mass p s = 1 := by
  classical
  have h (z : Ω) : ∑ f : V → Bool, ∏ x, coin (p z x) (f x) = 1 := by
    simpa using conditional (p z) ∅
  simp only [mass, Fintype.sum_prod_type, ← sum_div, h, sum_const, card_univ,
    nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast (Fintype.card_pos (α := Ω)).ne')

theorem event_probability (p : Ω → V → ℝ) (v : Fin m → V) :
    probability (mass p) contains v =
      (∑ z, ∏ x ∈ univ.image v, p z x) / Fintype.card Ω := by
  unfold probability contains mass
  rw [Fintype.sum_prod_type, sum_div]
  apply sum_congr rfl
  intro z _
  rw [← conditional (p z) (univ.image v), sum_div]
  apply sum_congr rfl
  intro f _
  split <;> simp

end Sampling

section Selection

variable {V Ω K α : Type*} [Fintype Ω] [AddCommGroup Ω] [Field K]
    [Fintype V] [DecidableEq V]

/-- Count the arrangements whose vertices all belong to the chosen set. -/
def count (v : α → Fin m → V) (S : Finset α) (A : Finset V) : ℝ :=
  ((S.filter fun x => ∀ i, v x i ∈ A).card : ℝ)

/-- The graph may contain repeated vertices in any respected or exceptional
arrangement. Only the generic failing arrangements require distinctness.
The two spectral hypotheses specify which short relations survive. -/
theorem select (hm : 2 ≤ m) (v : α → Fin m → V) (G B E : Finset α)
    (ι : ℝ →+* K) (p : Ω → V → ℝ) (χ : Ω → V → Freq m → K)
    (hp : ∀ z x, 0 ≤ p z x ∧ p z x ≤ 1)
    (hχ : ∀ z t x a, χ (z+t) x a = χ z x a * χ t x a)
    (hexp : ∀ z x, ι (p z x) =
      ι ((1/(m:ℝ))^2) * ∑ ij : Fin m × Fin m, χ z x (gap ij))
    (hgood : ∀ x ∈ G, let R := relation (fun z i => χ z (v x i))
      ∃ a : Fin m → Freq m, (∀ i, |(a i).val| = 1) ∧
        R (origin hm) ∧ R a ∧ R (opposite ∘ a))
    (hbad : ∀ x ∈ B, Function.Injective (v x) ∧
      ∀ a, relation (fun z i => χ z (v x i)) a ↔ a = origin hm)
    (u : ℕ) {N ρ η : ℝ} (hN : 0 < N) (hη : 0 < η) (hη' : η ≤ 1)
    (hg : ρ*N ≤ G.card) (hb : (B.card:ℝ) ≤ N)
    (he : (E.card:ℝ) ≤ ((1/(m:ℝ))^m)^u*N)
    (hu : 4 ≤ η * ρ * (3/2)^u) :
    ∃ A : Finset V, ((1/(m:ℝ))^m)^u * N ≤ count v G A ∧
      count v B A + count v E A ≤ η * count v G A := by
  let keep := fun (s : Ω × (V → Bool)) (x : α) => contains s (v x)
  let R := fun x => relation (fun z i => χ z (v x i))
  have hF (x) : (∑ z, ∏ i, p z (v x i)) / Fintype.card Ω = contribution (R x) :=
    fourier_average ι _ _ (fun z t i a => hχ z t (v x i) a)
      (fun z i => (hexp z (v x i)).trans (fejer ι _))
  have hg' (x : α) (hx : x ∈ G) :
      3/2 * (1/(m:ℝ))^m ≤ probability (mass p) keep x := by
    obtain ⟨a,ha,h₀,h₁,h₂⟩ := hgood x hx
    have h := gain (R := R x) hm a ha h₀ h₁ h₂
    change _ ≤ probability (mass p) contains (v x)
    rw [event_probability]
    rw [← hF] at h
    exact h.trans (div_le_div_of_nonneg_right (sum_le_sum fun z _ =>
      repeated_slots (v x) (p z) (hp z)) (Nat.cast_nonneg _))
  have hb' (x : α) (hx : x ∈ B) :
      probability (mass p) keep x ≤ (1/(m:ℝ))^m := by
    obtain ⟨hi,hr⟩ := hbad x hx
    change probability (mass p) contains (v x) ≤ _
    rw [event_probability]
    simp_rw [prod_image hi.injOn]
    rw [hF, baseline hm hr]
  have hm' : 0 < m := by omega
  obtain ⟨s,hs,hs'⟩ := amplify (mass p) keep (mass_nonneg hp) (mass_sum p)
    G B E u hN hη hη' (by positivity) hg hb he hg' hb' hu
  let A := univ.filter (fun x => ∀ i, (s i).2 x = true)
  have hc (S : Finset α) : surviving keep S s = count v S A := by
    unfold surviving count
    congr 2
    apply filter_congr
    intro x _
    simp only [keep, contains, A, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · exact fun h i j => h j _ ⟨i,rfl⟩
    · rintro h i _ ⟨j,rfl⟩
      exact h j i
  exact ⟨A, by rw [← hc]; exact hs, by simp only [← hc]; exact hs'⟩

end Selection
end
end Scales.Upper.Selection

#print axioms Scales.Upper.Selection.quarter
#print axioms Scales.Upper.Selection.gain
#print axioms Scales.Upper.Selection.amplify
#print axioms Scales.Upper.Selection.fejer
#print axioms Scales.Upper.Selection.fourier_average
#print axioms Scales.Upper.Selection.select
