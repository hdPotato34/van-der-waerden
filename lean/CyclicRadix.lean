import DetectBasic

/-! A periodic orbit with integer ratio ⌊Q/2⌋. Small differences at two
successive coordinates force the integer carry between them to vanish. -/
namespace Scales.Table
noncomputable section
open Finset
open Int (fract)

def cyclicRadix (D Q N : ℕ) (i : Fin D) : ℝ :=
  ((Q/2 : ℕ) : ℝ)^i.val / N

private theorem cyclic_step {b : ℕ} {x y : ℝ}
    (h : |(b : ℝ) * (fract x - fract y)| < 1/2)
    (h' : |fract ((b : ℝ) * x) - fract ((b : ℝ) * y)| < 1/2) :
    fract ((b : ℝ) * x) - fract ((b : ℝ) * y) = (b : ℝ) * (fract x - fract y) := by
  let z : ℤ := (b : ℤ) * (⌊x⌋ - ⌊y⌋) - (⌊(b : ℝ) * x⌋ - ⌊(b : ℝ) * y⌋)
  have hz : fract ((b : ℝ) * x) - fract ((b : ℝ) * y) -
      (b : ℝ) * (fract x - fract y) = (z : ℝ) := by
    simp only [fract, z, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    ring
  have h1 : |(z : ℝ)| < 1 := by
    rw [← hz]
    exact (abs_sub _ _).trans_lt ((add_lt_add h' h).trans_eq (by norm_num))
  have h2 : |z| < 1 := by exact_mod_cast h1
  obtain ⟨_,_⟩ := abs_lt.mp h2
  rw [show z = 0 by omega, Int.cast_zero] at hz
  exact sub_eq_zero.mp hz

theorem cyclic_separation {D Q N n m : ℕ} (hQ : 4 ≤ Q) (hN : 0 < N)
    (hs : N ≤ (Q/2)^D) (hn : n % N ≠ m % N) :
    ∃ v : Fin D, 1 / (Q : ℝ) ≤
      |fract (cyclicRadix D Q N v * m) - fract (cyclicRadix D Q N v * n)| := by
  cases D with
  | zero =>
    rw [pow_zero] at hs
    have : N = 1 := by omega
    rw [this, Nat.mod_one, Nat.mod_one] at hn
    exact (hn rfl).elim
  | succ D =>
    by_contra! hall
    let b := Q/2
    let r := fun j : ℕ => (b : ℝ)^j / N
    let v := fun j : ℕ => fract (r j * m) - fract (r j * n)
    have hv (j : ℕ) (hj : j ≤ D) : |v j| < 1 / (Q : ℝ) := hall ⟨j,Nat.lt_succ_of_le hj⟩
    have hb : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by unfold b; omega)
    have hq : (4 : ℝ) ≤ Q := by exact_mod_cast hQ
    have hq' : 0 < (Q : ℝ) := by linarith
    have hh : 2 * (b : ℝ) ≤ Q := by exact_mod_cast (show 2*b ≤ Q by unfold b; omega)
    have hhalf (j : ℕ) (hj : j ≤ D) : |(b : ℝ) * v j| < 1/2 := by
      rw [abs_mul, abs_of_pos hb]
      refine (mul_lt_mul_of_pos_left (hv j hj) hb).trans_le ?_
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hq' (by norm_num)]
      linarith
    have he (j : ℕ) (hj : j ≤ D) : v j = (b : ℝ)^j * v 0 := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hnext : r (j+1) = (b : ℝ) * r j := by
          unfold r
          rw [pow_succ', mul_div_assoc]
        rw [pow_succ', mul_assoc, ← ih (by omega)]
        change fract (r (j+1) * m) - fract (r (j+1) * n) = _
        rw [hnext, mul_assoc, mul_assoc]
        apply cyclic_step (hhalf j (by omega))
        have h := hv (j+1) hj
        simp only [v, hnext, mul_assoc] at h
        exact h.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
    have hsmall : |(b : ℝ)^(D+1) * v 0| < 1/2 := by
      rw [pow_succ', mul_assoc, ← he D le_rfl]
      exact hhalf D le_rfl
    have hlt : |(N : ℝ) * v 0| < 1 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b : ℝ)^(D+1))] at hsmall
      have hle : (N : ℝ) ≤ (b : ℝ)^(D+1) := by exact_mod_cast hs
      exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans_lt
        (hsmall.trans (by norm_num))
    have hres (u : ℕ) : (N : ℝ) * fract (r 0 * u) = (u % N : ℕ) := by
      rw [show r 0 * u = (u : ℝ) / N by unfold r; rw [pow_zero]; ring,
        Int.fract_div_natCast_eq_div_natCast_mod, mul_div_cancel₀ _ (by positivity)]
    unfold v at hlt
    rw [mul_sub, hres, hres] at hlt
    have hi : |((m % N : ℕ) : ℤ) - ((n % N : ℕ) : ℤ)| < 1 := by exact_mod_cast hlt
    obtain ⟨_,_⟩ := abs_lt.mp hi
    omega

private theorem fract_period {r : ℝ} {N : ℕ} (n : ℕ)
    (hr : ∃ z : ℤ, r * N = z) : fract (r * (n % N : ℕ)) = fract (r * n) := by
  obtain ⟨z,hz⟩ := hr
  have h : (n : ℝ) = (n % N : ℕ) + (N : ℝ) * (n / N : ℕ) := by
    exact_mod_cast (Nat.mod_add_div n N).symm
  rw [h, mul_add, ← mul_assoc, hz, ← Int.cast_natCast (n / N), ← Int.cast_mul,
    Int.fract_add_intCast]

private theorem cell_period {r : ℝ} {N : ℕ} (U n : ℕ)
    (hr : ∃ z : ℤ, r * N = z) : cell U (r * (n % N : ℕ)) = cell U (r * n) := by
  unfold cell
  rw [fract_period n hr]

private theorem label_period {D S : ℕ} {ι : Type} (T : Table D S ι)
    (U N n : ℕ) (θ : Fin D → ℝ) (z : Fin D → ℤ)
    (he : ∀ i, θ i * N = (z i : ℝ)) : T.label U θ (n % N) = T.label U θ n := by
  have hp (p : ι) : dot (T.row p) θ * N = ((∑ i, T.row p i * z i : ℤ) : ℝ) := by
    unfold dot
    rw [sum_mul, Int.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc, he, Int.cast_mul]
  have hv : T.vals θ (n % N) = T.vals θ n := by
    funext p
    apply fract_period
    exact ⟨_, hp p⟩
  unfold label
  rw [hv]
  apply Prod.ext
  · funext i
    apply cell_period
    exact ⟨_, he i⟩
  · apply Prod.ext
    · funext p
      apply cell_period
      exact ⟨_, hp p⟩
    · apply Prod.ext
      · funext p
        apply cell_period
        refine ⟨T.c p * ∑ i, T.row p i * z i, ?_⟩
        rw [mul_assoc, hp, Int.cast_mul]
      · rfl

theorem label_mod {D S : ℕ} {ι : Type} (T : Table D S ι)
    (U Q N n : ℕ) (hN : 0 < N) :
    T.label U (cyclicRadix D Q N) (n % N) = T.label U (cyclicRadix D Q N) n := by
  refine label_period T U N n _ (fun i => ((Q/2 : ℕ) : ℤ)^i.val) ?_
  intro i
  unfold cyclicRadix
  rw [div_mul_cancel₀ _ (by positivity), Int.cast_pow, Int.cast_natCast]

end
end Scales.Table
#print axioms Scales.Table.cyclic_separation
#print axioms Scales.Table.label_mod
