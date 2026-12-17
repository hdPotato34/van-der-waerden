import LCRadix
import LSSigned
import LNSign
import LNCover

/-! Small discrepancy on every nonconstant cyclic progression. -/
noncomputable section
namespace Scales.Convolution.Num
open Real Scales.Balance

def CycleBalance (p k : ℕ) (ε : ℝ) (χ : ℕ → Bool) : Prop :=
  (∀ a, χ (a%p) = χ a) ∧
  ∀ a d : ℕ, 0 < d → d < p →
    |score (fun j : Fin k => a+j.val*d) χ| < ε*k

theorem signed_cycle {u t k p : ℕ} {ε : ℝ}
    (hu : 65536 ≤ u) (ht : t ≤ 2*u^4) (hk : K u ≤ k) (hk' : k ≤ K (u+1))
    (he : 1/(2:ℝ)^u ≤ ε) (hp : Nat.Prime p) (hkp : k ≤ p)
    (hsize : p ≤ Q u t^(b u t^n u)) :
    ∃ χ : ℕ → Bool, CycleBalance p k ε χ := by
  have h₂ : 2 ≤ k :=
    le_trans (Nat.le_self_pow (by have := upos hu; positivity : 6*u^8 ≠ 0) _) hk
  let F := fun a : ℕ => label u t p a
  let W := fun a : ℕ × ℕ => fun i : Fin k => F (a.1+i.val*a.2)
  have he' : 0 < ε := lt_of_lt_of_le (by positivity) he
  obtain ⟨f,hf⟩ := signed_coded W (radix_coded u t k p h₂ hu ht)
    (2^t) (by positivity) he' (sign_budget hu ht hk hk' he)
  refine ⟨fun a => f (F a),fun a => congrArg f (radixLabel_mod_nat _ _ _ _ _ _ _ hp.pos a),?_⟩
  intro a d hd hdp
  refine hf (a,d) (fun J hJ => ?_)
  exact radix_ordinary (N := D u t) (H := H u t) (T := T u)
    h₂ (n_pos hu) (b_lower hu ht) (depth_le_b hu ht) (le_refl _) (le_refl _)
    (k_power hk') (grid_power hu ht) (width_power hu ht) (D_power hu ht)
    hp hkp hsize a d hd hdp J hJ

theorem binary_cycle {u k : ℕ} (hu : 65536 ≤ u)
    (hk : K u ≤ k) (hk' : k ≤ K (u+1)) :
    ∃ p : ℕ, Nat.Prime p ∧ k < p ∧
      (1-13/(u:ℝ)) * (sqrt (8/(27*log 2)) * sqrt ((log (k:ℝ))^3)) ≤
        log (log (p:ℝ)) ∧
      ∃ χ : ℕ → Bool, CycleBalance p k (1/2^u) χ := by
  have h₂ : 2 ≤ k :=
    le_trans (Nat.le_self_pow (by have := upos hu; positivity : 6*u^8 ≠ 0) _) hk
  obtain ⟨p,hp,hbig,hl,hsize⟩ := prime hu (le_refl (2*u^4))
  have hkp := (hk'.trans (K_mono (by omega : u+1 ≤ u+3))).trans_lt hbig
  exact ⟨p,hp,hkp, binary_growth hu h₂ hk' hl,
    signed_cycle hu le_rfl hk hk' le_rfl hp hkp.le hsize⟩

theorem small_fraction {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, 65536 ≤ j ∧ ∀ u : ℕ, j ≤ u → 6/(2:ℝ)^u ≤ ε := by
  obtain ⟨a,ha⟩ := exists_nat_gt (6/ε)
  refine ⟨max 65536 a,le_max_left _ _,fun u hu => ?_⟩
  have h₁ : (a:ℝ) ≤ (2:ℝ)^u := by
    exact_mod_cast (le_max_right _ _).trans (hu.trans (Nat.lt_two_pow_self.le))
  exact (div_le_iff₀ (by positivity)).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp (ha.le.trans h₁))

theorem balanced_primes {c ε : ℝ} (hc : c < sqrt (8/(27*log 2))) (he : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ p : ℕ, Nat.Prime p ∧ k < p ∧
        c*sqrt ((log k)^3) ≤ log (log (p:ℝ)) ∧
        ∃ χ : ℕ → Bool, CycleBalance p k ε χ := by
  obtain ⟨i,hi⟩ := coefficient_cover hc
  obtain ⟨j,_,hj⟩ := small_fraction he
  obtain ⟨k₀,h₀⟩ := K_cover (max i j)
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨u,h,hu,hk₁,hk₂⟩ := h₀ k hk
  obtain ⟨p,hp,hkp,hl,χ,hm,hs⟩ := binary_cycle hu hk₁ hk₂.le
  refine ⟨p,hp,hkp,?_,χ,hm,fun a d hd hd' => ?_⟩
  · rw [← mul_assoc] at hl
    exact (mul_le_mul_of_nonneg_right
      (hi u ((le_max_left _ _).trans h) 13 (by norm_num)).le (sqrt_nonneg _)).trans hl
  · exact (hs a d hd hd').trans_le (mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 6) (by positivity)).trans
        (hj u ((le_max_right _ _).trans h))) (Nat.cast_nonneg _))

#print axioms signed_cycle
#print axioms binary_cycle
#print axioms balanced_primes
end Scales.Convolution.Num
