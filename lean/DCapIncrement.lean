import DOutputScore

/-! The signed root criterion gives exactly the progressions required
by the earlier density increment argument. -/
noncomputable section
namespace Scales.Double.Density
open Scales.Upper Scales.Upper.Completion Scales.Upper.CountGap
open Scales.Upper.IntervalStep Scales.Double.Order Real Finset
open scoped BigOperators Classical

variable {k n p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

omit [Fact p.Prime] in
lemma same_location {x y : ℕ} (hx : x < p) (hy : y < p) (he : (x:F) = y) : x = y := by
  simpa only [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] using congrArg ZMod.val he

omit [Fact p.Prime] in
lemma cap_of_no_increment {D I : F → ℝ} {L c : ℝ} (hn : n ≤ p) (hL : 0 ≤ L)
    (hc : 0 ≤ c) (hI : unitBound I) (hDI : ∀ x, D x ≤ I x)
    (hno : ¬Increment (fun S : Finset F => Ordinary (restrictCell n S)) D I L c) :
    Capped (signedRoot D I c) L := by
  intro a d m hd hb
  let f := fun j : ℕ => ((a+j*d:ℕ) : F)
  let S := (range m).image f
  have hor : Ordinary (restrictCell p S) := by
    refine ⟨a,d,m,hd,?_⟩
    ext t
    constructor
    · intro ht
      obtain ⟨hp,ht⟩ := mem_filter.mp ht
      obtain ⟨j,hj,he⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨j,hj,same_location (hb j (mem_range.mp hj)) (mem_range.mp hp) he⟩
    · intro ht
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨mem_range.mpr (hb j (mem_range.mp hj)),mem_image.mpr ⟨j,hj,rfl⟩⟩
  have hi : Set.InjOn f ↑(range m) := by
    intro i hi j hj he
    have hh := same_location (hb i (mem_range.mp hi)) (hb j (mem_range.mp hj)) he
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hh)
  change ∑ j ∈ range m, signedRoot D I c (f j) ≤ L
  rw [← sum_image (f:=signedRoot D I c) hi]
  change ∑ x ∈ S, signedRoot D I c x ≤ L
  have he : 2 * (∑ x ∈ S, signedRoot D I c x) =
      (∑ x ∈ S, D x) - c * (∑ x ∈ S, I x) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl (fun x _ => by unfold signedRoot;ring)
  by_cases hlen : L ≤ ∑ x ∈ S, I x
  · have hl : (∑ x ∈ S, D x) ≤ c * (∑ x ∈ S, I x) :=
      le_of_not_gt (fun e => hno ⟨S,PrimePartition.restrict hn hor,hlen,e⟩)
    linarith
  · have hl := sum_le_sum (s:=S) (fun x _ => hDI x)
    have h0 := mul_nonneg hc (sum_nonneg (s:=S) (fun x _ => (hI x).1))
    linarith

def SignedTest (p k : ℕ) [Fact p.Prime] (L ξ : ℝ) :=
  k ≤ p → ∀ (D I : ZMod p → ℝ) (c : ℝ),
    unitBound D → unitBound I → 0 ≤ c → c ≤ 2 →
    Capped (signedRoot D I c) L → Approx k D I c ξ

theorem interval_increment (hk : 3 ≤ k) (hp : 2*n < p) (hp' : p < 4*n)
    {A : Finset ℕ} (hA : A ⊆ range n)
    (hf : ∀ x d : ℕ, 0 < d → (∀ j : Fin k, x + j.val*d ∈ A) → False)
    {r L : ℝ} (hr : 2 ≤ r) (hL : 0 ≤ L)
    (hd : 1/r ≤ (A.card : ℝ) / n) (hn : 16 * k * r^k ≤ (n : ℝ))
    (ht : SignedTest p k L (error k r)) :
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
  have hi : Increment (fun S : Finset (ZMod p) => Ordinary (restrictCell n S))
      (ind (embed p A)) (ind (embed p (range n))) L (gain k*δ) := by
    by_contra h
    have hc := mul_nonneg (zero_le_one.trans hl1) hd0.le
    have hI := ind_unit (embed p (range n))
    have hcap := cap_of_no_increment hp0.le hL hc hI (ind_subset hA) h
    exact Completion.contradiction hk0 _ _ δ (gain k) (error k r)
      (δ^k / (256 * (k : ℝ)^2)) (ind_unit _) hI hd0.le hd1 hl1 hl2 hl3
      (by unfold error; positivity) (by positivity) hξ hτ.le hm hg
      (ht hkp _ _ _ (ind_unit _) hI hc
        ((mul_le_of_le_one_right (zero_le_one.trans hl1) hd1).trans hl2) hcap)
  obtain ⟨S, hS, hlen, hinc⟩ := hi
  have hsub : restrictCell n S ⊆ range n := filter_subset _ _
  rw [indicator_sum hp0 (Subset.refl _) S, inter_eq_left.mpr hsub] at hlen hinc
  rw [indicator_sum hp0 hA S] at hinc
  exact ⟨restrictCell n S, hsub, hS, hlen, hinc⟩


#print axioms interval_increment
end Scales.Double.Density
