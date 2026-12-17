import CountGap
import CompletionTail
import Progression

/-! A relative density increment in a concrete interval, conditional
on the partition approximation for unit tests. The prime and the
geometry of the partition after restriction are supplied. -/

namespace Scales.Upper.IntervalStep
open Finset Completion CountGap
open scoped BigOperators
noncomputable section

variable {k p n : ℕ} [Fact p.Prime]

def gain (k : ℕ) : ℝ := 1 + 1 / (65536 * (k : ℝ)^2)

def error (k : ℕ) (r : ℝ) : ℝ := (1/r)^k / (32768 * (k : ℝ)^3)

def Ordinary (S : Finset ℕ) : Prop :=
  ∃ x d m : ℕ, 0 < d ∧ S = (range m).image (fun j => x + j*d)

def restrictCell (n : ℕ) (S : Finset (ZMod p)) : Finset ℕ :=
  (range n).filter (fun a => (a : ZMod p) ∈ S)

/-- External hypothesis on all real tests of order s and bound one.
Empty intersections are allowed as length-zero progressions. -/
def TestPartitions (p n s : ℕ) [Fact p.Prime] (L ξ : ℝ) : Prop :=
  ∀ V : ZMod p → ℝ, unitBound V →
    (∀ f : ZMod p → ℂ, ‖𝔼 t, f t * (V t : ℂ)‖ ≤ Progression.gowers s f) →
    ∃ (m : ℕ) (f : ZMod p → Fin m) (v : Fin m → ℝ),
      (∀ a, Ordinary (restrictCell n (cell f a))) ∧
      (m : ℝ) * L / p ≤ ξ ∧ (𝔼 t, |V t - v (f t)|) ≤ ξ

private theorem avg_eq (u : ZMod p → ℝ) : avg u = 𝔼 t, u t := by
  rw [Fintype.expect_eq_sum_div_card, avg, ← mul_sum, mass, div_eq_inv_mul]

theorem completion_eq (i : Fin k) (g : Fin k → ZMod p → ℝ) :
    complete i g = Progression.completion i g := by
  funext t
  unfold complete Progression.completion
  rw [avg_eq]
  apply expect_congr rfl
  intro y _
  apply prod_congr rfl
  intro j _
  rw [nsmul_eq_mul, nsmul_eq_mul]
  congr 1
  ring

theorem partitions (hk : 2 ≤ k) (hkp : k ≤ p) {L ξ : ℝ}
    (ht : TestPartitions p n (k-1) L ξ) :
    Partitions k (fun S : Finset (ZMod p) => Ordinary (restrictCell n S)) L ξ := by
  intro i g hg
  obtain ⟨hv, hf⟩ := Progression.completion_test hk hkp i g (fun j _ x => hg j x)
  obtain ⟨m, f, v, hP, hm, herr⟩ := ht _ hv hf
  refine ⟨m, f, v, hP, ?_, ?_⟩
  · rw [mass, ZMod.card, mul_assoc, ← div_eq_inv_mul]
    exact hm
  · rw [completion_eq, avg_eq]
    exact herr

omit [Fact p.Prime] in
theorem gain_bounds (hk : 0 < k) :
    1 ≤ gain k ∧ gain k ≤ 2 ∧ gain k ^ (k-1) ≤ 3 := by
  let u : ℝ := 1 / (65536 * (k : ℝ)^2)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hu : 0 ≤ u := by unfold u; positivity
  have hm (j : ℕ) (hj : j ≤ k) : 1 + 2 * j * u ≤ 2 := by
    have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
    have hh : (k : ℝ) ≤ (k : ℝ)^2 := by
      rw [sq]
      exact le_mul_of_one_le_left (by positivity) hk'
    have he : 2 * j * u ≤ 1 := by
      unfold u
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith only [hj', hh, hk']
    linarith
  have hs (j : ℕ) (hj : j ≤ k) : (1 + u)^j ≤ 1 + 2 * j * u := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hw := ih (by omega)
      have ht := mul_le_mul_of_nonneg_right (hw.trans (hm j (by omega))) hu
      rw [pow_succ, Nat.cast_succ]
      linarith only [hw, ht]
  change 1 ≤ 1 + u ∧ 1 + u ≤ 2 ∧ (1 + u)^(k-1) ≤ 3
  refine ⟨le_add_of_nonneg_right hu, ?_, ?_⟩
  · simpa using (hs 1 hk).trans (hm 1 hk)
  · exact ((hs _ (Nat.sub_le k 1)).trans (hm _ (Nat.sub_le k 1))).trans (by norm_num)

theorem parameters {δ r : ℝ} (hk : 0 < k) (hr : 2 ≤ r) (hd : 1/r ≤ δ) :
    128 * k * error k r ≤ δ^k / (256 * (k : ℝ)^2) ∧
    4 * δ^(k-1) * ((gain k - 1) * δ) = δ^k / (256 * (k : ℝ)^2) / 64 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hr' : 0 < r := by linarith
  constructor
  · have hw := pow_le_pow_left₀ (by positivity) hd k
    calc
      _ = (1/r)^k / (256 * (k : ℝ)^2) := by unfold error; field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right hw (by positivity)
  · have he : δ^(k-1) * δ = δ^k := by rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [gain, add_sub_cancel_left]
    field_simp
    linarith only [he]

omit [Fact p.Prime] in
theorem indicator_sum (hp : n < p) {A : Finset ℕ} (hA : A ⊆ range n)
    (S : Finset (ZMod p)) :
    (∑ t ∈ S, ind (embed p A) t) = ((restrictCell n S ∩ A).card : ℝ) := by
  have he : S.filter (fun t => t ∈ embed p A) = embed p (restrictCell n S ∩ A) := by
    ext t
    constructor
    · intro ht
      obtain ⟨hs, ha⟩ := mem_filter.mp ht
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨x, mem_inter.mpr ⟨mem_filter.mpr ⟨hA hx, hs⟩, hx⟩, rfl⟩
    · intro ht
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
      obtain ⟨hr, ha⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hr).2, mem_image.mpr ⟨x, ha, rfl⟩⟩
  unfold ind
  rw [sum_boole, he, embed]
  congr 1
  apply card_image_iff.mpr
  intro a ha b hb he'
  have ha' := (mem_range.mp (hA (mem_inter.mp ha).2)).trans hp
  have hb' := (mem_range.mp (hA (mem_inter.mp hb).2)).trans hp
  simpa only [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] using
    congrArg ZMod.val he'

/-- An ordinary progression in [0,n) with relative density gain. The
partition approximation is required only for tests of order k-1 and
bound one. The same error is used at every density at least 1/r. -/
theorem interval_increment (hk : 3 ≤ k) (hp : 2*n < p) (hp' : p < 4*n)
    {A : Finset ℕ} (hA : A ⊆ range n)
    (hf : ∀ x d : ℕ, 0 < d → (∀ j : Fin k, x + j.val*d ∈ A) → False)
    {r L : ℝ} (hr : 2 ≤ r) (hL : 0 ≤ L)
    (hd : 1/r ≤ (A.card : ℝ) / n) (hn : 16 * k * r^k ≤ (n : ℝ))
    (ht : TestPartitions p n (k-1) L (error k r)) :
    ∃ S : Finset ℕ, S ⊆ range n ∧ Ordinary S ∧ L ≤ (S.card : ℝ) ∧
      gain k * ((A.card : ℝ) / n) * S.card < ((S ∩ A).card : ℝ) := by
  let δ : ℝ := (A.card : ℝ) / n
  have hk0 : 0 < k := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp0 : n < p := by omega
  have hr0 : 0 < r := by linarith
  have hd0 : 0 < δ := lt_of_lt_of_le (by positivity : 0 < 1/r) hd
  have hd1 : δ ≤ 1 := by
    apply (div_le_iff₀ hn0).mpr
    rw [one_mul]
    exact_mod_cast ((card_le_card hA).trans_eq (card_range n))
  have hkp : k ≤ p := by
    have h1 : 1 ≤ r^k := one_le_pow₀ (by linarith)
    have h2 := (le_mul_of_one_le_right (by positivity : 0 ≤ 16 * (k : ℝ)) h1).trans hn
    exact le_trans (by exact_mod_cast (show (k : ℝ) ≤ n by linarith)) hp0.le
  have hm := mean_density hp0 hA (δ := δ) (div_mul_cancel₀ _ hn0.ne')
  have hg := count_gap hk hp hp' hA (free_of_increasing hk0 hf) hr hd hn
  obtain ⟨hl1, hl2, hl3⟩ := gain_bounds hk0
  obtain ⟨hξ, hτ⟩ := parameters hk0 hr hd
  obtain ⟨S, hS, hlen, hinc⟩ := Completion.increment hk0 _ _ _ L δ (gain k) (error k r)
    (δ^k / (256 * (k : ℝ)^2)) (ind_unit _) (ind_unit _) (ind_subset hA)
    hL hd0.le hd1 hl1 hl2 hl3 (by unfold error; positivity) (by positivity)
    hξ hτ.le hm hg (partitions (by omega : 2 ≤ k) hkp ht)
  have hsub : restrictCell n S ⊆ range n := filter_subset _ _
  rw [indicator_sum hp0 (Subset.refl _) S, inter_eq_left.mpr hsub] at hlen hinc
  rw [indicator_sum hp0 hA S] at hinc
  exact ⟨restrictCell n S, hsub, hS, hlen, hinc⟩

#print axioms completion_eq
#print axioms partitions
#print axioms gain_bounds
#print axioms parameters
#print axioms indicator_sum
#print axioms interval_increment

end
end Scales.Upper.IntervalStep
