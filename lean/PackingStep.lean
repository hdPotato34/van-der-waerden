import Packing

/-! A single change of scale. We reserve a factor 32 before detection,
and (2 Q H) after detection. No rounding of the new interval is needed. -/

noncomputable section
namespace Scales.Upper.Return
open Finset

variable {t k N M J Q H j l : ℕ}

def rise (k n : ℕ) (β : Fin t → ℝ) (i : Fin t) : ℝ := (n:ℝ)^k * β i

lemma rise_dot (k n : ℕ) (a : Fin t → ℤ) (β : Fin t → ℝ) :
    dot a (rise k n β) = (n:ℝ)^k * dot a β := dot_scale a _ β

def hit (k M R : ℕ) (β : Fin t → ℝ) := ∃ n : ℕ, 1 ≤ n ∧ n ≤ M ∧
  ∀ i, near ((n:ℝ)^k * β i) (1 / R)

lemma hit.back {R : ℕ} {β : Fin t → ℝ} (h : hit k N R (rise k j β))
    (hj : 1 ≤ j) (hN : j*N ≤ M) : hit k M R β := by
  obtain ⟨n,hn,hn',h⟩ := h
  refine ⟨j*n, Nat.mul_pos hj hn, (Nat.mul_le_mul_left _ hn').trans hN, fun i => ?_⟩
  rw [Nat.cast_mul, mul_comm (j : ℝ), mul_pow, mul_assoc]
  exact h i

lemma near.rise {x ε : ℝ} (h : near x ε) (j k : ℕ) : near ((j:ℝ)^k*x) ((j:ℝ)^k*ε) := by
  simpa only [Nat.cast_pow] using h.mul (j^k)

lemma separation {β y : Fin t → ℝ} {z a : Fin t → ℤ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hj : 1 ≤ j) (hj' : j ≤ J)
    (hy : ∀ i, y i = (j:ℝ) * β i - z i)
    (ha : ∀ b : ℤ, 1/(8*(N:ℝ)^k) ≤ |dot a (rise k j β) - b|) :
    2 * ((j:ℝ) * (1 / (((32*J*N:ℕ):ℝ)^k))) < |dot a y| := by
  have hJ : 1 ≤ J := hj.trans hj'
  have h := ha (((j:ℤ)^(k-1)) * ∑ i, a i * z i)
  rw [rise_dot, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      show (j:ℝ)^k = (j:ℝ)^(k-1) * j by rw [← pow_succ, Nat.sub_add_cancel hk],
      mul_assoc, ← mul_sub, ← scale_back hy a, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (j:ℝ)^(k-1))] at h
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ (j:ℝ)^(k-1))
  apply lt_of_lt_of_le _ h
  push_cast
  have hscale : 16 * (j:ℝ)^k < 32^k * (J:ℝ)^k := by
    have h32 : (16:ℝ) < 32^k := lt_of_lt_of_le (by norm_num : (16:ℝ) < 32)
      (le_self_pow₀ (by norm_num) (by omega))
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h32
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj') k) (by positivity) (by positivity)
  rw [mul_pow, mul_pow]
  have hp : (j:ℝ)^(k-1) * j = (j:ℝ)^k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  field_simp
  nlinarith only [hscale, hp]

lemma shrink {β : Fin t → ℝ} {a : Fin t → ℤ}
    (hj : j ≤ J) (hJ : 0 < J) (hN : 0 < N)
    (h : near (dot a β) (1 / (((32*J*N:ℕ):ℝ)^k))) :
    near (dot a (rise k j β)) (1 / (N:ℝ)^k) := by
  rw [rise_dot]
  apply (h.rise j k).mono
  push_cast
  rw [mul_pow, ← mul_div_assoc, mul_one]
  have hp : (j:ℝ) ≤ 32 * (J:ℝ) := by exact_mod_cast (by omega : j ≤ 32*J)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp _) (by positivity)

lemma transport {x : ℝ} (hk : 1 ≤ k) (hl : l ≤ H) (hN : 0 < N)
    (h : near ((l:ℝ) * x) (H / (N:ℝ)^k)) :
    near ((l:ℝ)^k*x) ((H:ℝ)^k / (N:ℝ)^k) := by
  rw [show (l:ℝ)^k = (l:ℝ)^(k-1)*l by rw [← pow_succ, Nat.sub_add_cancel hk], mul_assoc]
  apply (h.rise l (k-1)).mono
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl : (l:ℝ) ≤ H) (k-1))
    (Nat.cast_nonneg H)).trans (by rw [← pow_succ, Nat.sub_add_cancel hk])

lemma preserve {β : Fin t → ℝ} {a b : Fin t → ℤ}
    (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hH : 1 ≤ H) (hM : 1 ≤ M)
    (hl : l ≤ H) (n : Fin Q) (hN : N = 2*Q*H*M)
    (ha : near ((l:ℝ) * dot a β) (H / (N:ℝ)^k))
    (hb : near (dot b β) (1 / (N:ℝ)^k)) :
    near (dot (shift a b n.val) (rise k l β)) (1 / (M:ℝ)^k) := by
  have hN' : 0 < N := by rw [hN]; positivity
  rw [dot_shift, rise_dot, rise_dot]
  have hb' : near ((l:ℝ)^k*dot b β) ((H:ℝ)^k/(N:ℝ)^k) := by
    apply (hb.rise l k).mono
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast hl) k) (by positivity)
  apply (hb'.add ((transport hk hl hN' ha).mul n.val)).mono
  have hq : 1 + (n.val:ℝ) ≤ (2*Q:ℝ)^k :=
    (show 1 + (n.val:ℝ) ≤ 2*Q by exact_mod_cast (by omega : 1+n.val ≤ 2*Q)).trans
      (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2*Q)) (by omega))
  rw [show (H:ℝ)^k / (N:ℝ)^k + n.val * ((H:ℝ)^k / (N:ℝ)^k) =
    (1+n.val) * ((H:ℝ)^k / (N:ℝ)^k) by ring, hN]
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_right hq (by positivity))
  rw [mul_pow, mul_pow]
  apply le_of_eq
  field_simp
  simp only [mul_pow]

#print axioms separation
#print axioms preserve
end Scales.Upper.Return
