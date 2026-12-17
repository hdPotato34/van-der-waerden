import Completion
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Prod

/-!
# The initial count discrepancy for an interval

Ordered pairs consist of a starting point and a common difference,
including zero. Ordinary progressions are expressed using signed integer
steps, so descending progressions are allowed.
-/

namespace Scales.Upper.CountGap
open Finset Completion
noncomputable section

variable {k n p : ℕ} [NeZero p] {A : Finset ℕ}

def Free (k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x d : ℤ, (∀ j : Fin k, ∃ a ∈ A, (a : ℤ) = x + j.val * d) → d = 0

/-- It suffices to exclude progressions with positive natural steps.
A negative integer step can be reversed. -/
theorem free_of_increasing (hk : 0 < k)
    (ha : ∀ x d : ℕ, 0 < d → (∀ j : Fin k, x + j.val*d ∈ A) → False) : Free k A := by
  have pos (x d : ℤ) (hd : 0 < d)
      (h : ∀ j : Fin k, ∃ a ∈ A, (a : ℤ) = x + j.val*d) : False := by
    obtain ⟨a, _, h0⟩ := h ⟨0, hk⟩
    simp at h0
    apply ha a d.toNat (by omega)
    intro j
    obtain ⟨b, hb, he⟩ := h j
    have eq : a + j.val*d.toNat = b := by
      apply (Nat.cast_injective (R := ℤ))
      rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hd.le, h0, he]
    rwa [eq]
  intro x d h
  rcases lt_trichotomy d 0 with hd | hd | hd
  · exfalso
    apply pos (x + ((k : ℤ) - 1)*d) (-d) (by omega)
    intro j
    obtain ⟨b, hb, he⟩ := h ⟨k - 1 - j.val, by omega⟩
    refine ⟨b, hb, ?_⟩
    rw [he]
    change x + ((k - 1 - j.val : ℕ) : ℤ) * d = _
    rw [show ((k - 1 - j.val : ℕ) : ℤ) = (k : ℤ) - 1 - j.val by omega]
    ring
  · exact hd
  · exact (pos x d hd h).elim

def embed (p : ℕ) (A : Finset ℕ) : Finset (ZMod p) := A.image Nat.cast

def pairs (k : ℕ) (s : Finset (ZMod p)) :=
  (univ : Finset (ZMod p × ZMod p)).filter (fun z => ∀ j : Fin k, z.1 + j.val • z.2 ∈ s)

def ind (s : Finset (ZMod p)) (x : ZMod p) : ℝ := if x ∈ s then 1 else 0

omit [NeZero p] in
private lemma cast_inj {a b : ℕ} (ha : a < p) (hb : b < p)
    (he : (a : ZMod p) = b) : a = b := by
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val he

/-- All lifts in the interval have zero second differences in ℤ. -/
theorem no_wrap (hp : 2 * n < p) (hA : A ⊆ range n) (x y : ZMod p)
    (h : ∀ j : Fin k, x + j.val • y ∈ embed p A) :
    ∃ a d : ℤ, (∀ j : Fin k, ∃ b ∈ A, (b : ℤ) = a + j.val * d) ∧ (d = 0 → y = 0) := by
  let f (j : ℕ) := (x + j • y).val
  have hm (j : ℕ) (hj : j < k) : f j ∈ A := by
    obtain ⟨b, hb, he⟩ := mem_image.mp (h ⟨j, hj⟩)
    change (b : ZMod p) = x + j • y at he
    have hb' := mem_range.mp (hA hb)
    unfold f
    rw [← he, ZMod.val_natCast_of_lt (by omega : b < p)]
    exact hb
  have hf (j : ℕ) (hj : j < k) : f j < n := mem_range.mp (hA (hm j hj))
  have h2 (j : ℕ) (hj : j + 2 < k) : f (j + 2) + f j = f (j + 1) + f (j + 1) := by
    apply cast_inj (p := p)
    · have := hf (j + 2) hj
      have := hf j (by omega)
      omega
    · have := hf (j + 1) (by omega)
      omega
    simp only [f, Nat.cast_add, ZMod.natCast_zmod_val, nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  let d : ℤ := f 1 - (f 0 : ℤ)
  have hdiff (j : ℕ) (hj : j + 1 < k) : (f (j+1) : ℤ) - f j = d := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have := ih (by omega)
      have := h2 j hj
      change (f (j+2) : ℤ) - f (j+1) = d
      omega
  have hlin (j : ℕ) (hj : j < k) : (f j : ℤ) = f 0 + j * d := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [ih (by omega), hdiff j hj]
  refine ⟨f 0, d, fun j => ⟨f j.val, hm _ j.isLt, hlin _ j.isLt⟩, ?_⟩
  intro hd
  have he : f 1 = f 0 := by unfold d at hd; omega
  have he' := congrArg (fun a : ℕ => (a : ZMod p)) he
  simpa [f] using he'

/-- Only the zero-step progressions remain in an ordinary AP-free set. -/
theorem free_upper (hk : 0 < k) (hp : 2 * n < p) (hA : A ⊆ range n) (hf : Free k A) :
    (pairs k (embed p A)).card ≤ n := by
  have hs : pairs k (embed p A) ⊆ (embed p A).image (fun x => (x, 0)) := by
    rintro ⟨x, y⟩ h
    have hm := (mem_filter.mp h).2
    obtain ⟨a,d,ha,hd⟩ := no_wrap hp hA x y hm
    exact mem_image.mpr ⟨x, by simpa using hm ⟨0, hk⟩, by simp [hd (hf a d ha)]⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_image_le.trans
    ((card_le_card hA).trans_eq (card_range n))))

/-- Starts below n/2 and steps 1 through floor(n/(2k)) give this
many distinct ordered pairs, even before counting constants. -/
theorem interval_lower (hk : 0 < k) (hn : 2 * k ≤ n) (hp : n < p) :
    n ^ 2 ≤ 8 * k * (pairs k (embed p (range n))).card := by
  let m := (n + 1) / 2
  let q := n / (2 * k)
  have hq : 0 < q := Nat.div_pos hn (by omega)
  have hqn : q ≤ n := Nat.div_le_self _ _
  have hmn : m ≤ n := by unfold m; omega
  let s := range m ×ˢ range q
  let e (z : ℕ × ℕ) : ZMod p × ZMod p := (z.1, ↑(z.2 + 1))
  have hc : s.card ≤ (pairs k (embed p (range n))).card := by
    apply card_le_card_of_injOn e
    · rintro ⟨a,b⟩ hab
      change (a,b) ∈ range m ×ˢ range q at hab
      simp only [mem_product, mem_range] at hab
      apply mem_filter.mpr
      refine ⟨mem_univ _, fun j => ?_⟩
      have hd : 2 * (j.val * (b + 1)) ≤ n := by
        rw [← mul_assoc]
        exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 j.isLt.le) hab.2).trans
          (Nat.mul_div_le _ _)
      have ha : 2 * a < n := by unfold m at hab; omega
      exact mem_image.mpr ⟨a + j.val * (b + 1), mem_range.mpr (by omega),
        by simp only [e, Nat.cast_add, Nat.cast_mul, nsmul_eq_mul]⟩
    · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
      change (a,b) ∈ range m ×ˢ range q at hab
      change (c,d) ∈ range m ×ˢ range q at hcd
      simp only [mem_product, mem_range] at hab hcd
      have hx : a = c := cast_inj (p := p) (by omega) (by omega) (congrArg Prod.fst he)
      have hy : b+1 = d+1 := cast_inj (p := p) (by omega) (by omega) (congrArg Prod.snd he)
      exact Prod.ext hx (Nat.succ.inj hy)
  have h1 : n ≤ 2 * m := by unfold m; omega
  have h2 : n ≤ 4 * k * q := by
    calc
      n ≤ 2 * k * (q + 1) := (Nat.lt_mul_div_succ n (by omega : 0 < 2*k)).le
      _ ≤ 2 * k * (2 * q) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * k * q := by ring
  rw [show s.card = m * q by simp only [s, card_product, card_range]] at hc
  calc
    n ^ 2 = n * n := sq _
    _ ≤ (2 * m) * (4 * k * q) := Nat.mul_le_mul h1 h2
    _ = 8 * k * (m * q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hc

theorem count_ind (k : ℕ) (s : Finset (ZMod p)) (c : ℝ) :
    count (k := k) (fun _ t => c * ind s t) = c ^ k * (pairs k s).card / (p : ℝ)^2 := by
  have hc : (∑ y, ∑ x, ∏ j : Fin k, ind s (x + j.val • y)) = ((pairs k s).card : ℝ) := by
    unfold pairs
    rw [← sum_boole, Fintype.sum_prod_type, sum_comm]
    simp only [ind, prod_boole, mem_univ, forall_true_left]
  unfold count avg mass
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← mul_sum, ZMod.card]
  rw [hc]
  ring

omit [NeZero p] in
theorem ind_unit (s : Finset (ZMod p)) : unitBound (ind s) := by
  intro x
  unfold ind
  split <;> simp

omit [NeZero p] in
theorem ind_subset (hA : A ⊆ range n) (x : ZMod p) : ind (embed p A) x ≤ ind (embed p (range n)) x := by
  have hs : embed p A ⊆ embed p (range n) := image_mono _ hA
  by_cases h : x ∈ embed p A
  · simp [ind, h, hs h]
  · simpa [ind, h] using (ind_unit (embed p (range n)) x).1

theorem mean_ind (hp : n < p) (hA : A ⊆ range n) :
    avg (ind (embed p A)) = mass (ZMod p) * A.card := by
  have h : (embed p A).card = A.card :=
    card_image_iff.mpr fun _ ha _ hb =>
      cast_inj ((mem_range.mp (hA ha)).trans hp) ((mem_range.mp (hA hb)).trans hp)
  unfold avg ind
  rw [← mul_sum, sum_boole]
  simp [h]

theorem mean_density (hp : n < p) (hA : A ⊆ range n) {δ : ℝ} (hd : δ * n = A.card) :
    avg (ind (embed p A)) = δ * avg (ind (embed p (range n))) := by
  rw [mean_ind hp hA, mean_ind hp (Subset.refl _), card_range, ← hd]
  ring

private lemma gap_arithmetic {D N P K X Y : ℝ} (hD : 0 ≤ D) (hN : 0 ≤ N)
    (hP : 0 < P) (hK : 0 < K) (hp : P < 4*N)
    (hs : 16 * K ≤ D*N) (hx : X ≤ N) (hy : N^2 ≤ 8*K*Y) :
    K * (D / (256*K^2)) ≤ D * Y / P^2 - X / P^2 := by
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP.le hp.le 2) hD
  have h2 := mul_le_mul_of_nonneg_right hs hN
  have h3 := mul_le_mul_of_nonneg_left hx hK.le
  have h4 := mul_le_mul_of_nonneg_left hy hD
  field_simp
  linarith only [h1, h2, h3, h4]

/-- The discrepancy required by Completion.signed, with the precise
threshold τ = δ^k / (256 k²). It suffices that δ ≥ 1/r, independently
of the cardinality of A. The mean identity uses the actual density. -/
theorem count_gap (hk : 3 ≤ k) (hp : 2*n < p) (hp' : p < 4*n)
    (hA : A ⊆ range n) (hf : Free k A) {δ r : ℝ} (hr : 2 ≤ r)
    (hd : 1/r ≤ δ) (hn : 16 * k * r^k ≤ (n : ℝ)) :
    (k : ℝ) * (δ^k / (256 * (k : ℝ)^2)) ≤
      count (k := k) (fun _ t => δ * ind (embed p (range n)) t) -
      count (k := k) (fun _ => ind (embed p A)) := by
  have hk0 : 0 < k := by omega
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hr0 : 0 < r := by linarith
  have hd0 : 0 ≤ δ := (by positivity : 0 ≤ 1/r).trans hd
  have hn' : 2 * k ≤ n := by
    have h1 : 1 ≤ r^k := one_le_pow₀ (by linarith)
    have h2 := (le_mul_of_one_le_right (by positivity : 0 ≤ 16 * (k : ℝ)) h1).trans hn
    exact_mod_cast (show (2 : ℝ) * k ≤ n by linarith)
  have hs : 16 * (k : ℝ) ≤ δ^k * n := by
    have h1 := one_le_pow₀ ((div_le_iff₀ hr0).mp hd) (n := k)
    rw [mul_pow] at h1
    calc
      _ ≤ 16 * (k : ℝ) * (δ^k * r^k) := le_mul_of_one_le_right (by positivity) h1
      _ = δ^k * (16 * k * r^k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn (pow_nonneg hd0 _)
  have he : count (k := k) (fun _ => ind (embed p A)) =
      ((pairs k (embed p A)).card : ℝ) / (p : ℝ)^2 := by
    simpa only [one_mul, one_pow] using count_ind k (embed p A) 1
  rw [count_ind, he]
  apply gap_arithmetic (pow_nonneg hd0 _) (by positivity) (by exact_mod_cast (show 0 < p by omega)) hkr
    (by exact_mod_cast hp') hs
  · exact_mod_cast free_upper hk0 hp hA hf
  · exact_mod_cast interval_lower hk0 hn' (by omega : n < p)

#print axioms free_of_increasing
#print axioms no_wrap
#print axioms free_upper
#print axioms interval_lower
#print axioms count_ind
#print axioms ind_unit
#print axioms ind_subset
#print axioms mean_density
#print axioms count_gap

end
end Scales.Upper.CountGap
