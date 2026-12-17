import WeylKernel
import WeylCollision

/-! A failed simultaneous return yields an integer linear combination
with a large monomial sum and a coefficient separated from every integer. -/

namespace Scales.Upper.Weyl
open Finset Kernel

private theorem label_bound {t X : ℕ} (ht : 1 ≤ t) (hx : 2 < X) :
    2 * (Fintype.card (Label t X) : ℝ) * (1 / (X:ℝ)^(4*t)) < 1 := by
  have hh : (2:ℝ) < X := by exact_mod_cast hx
  have hp : (0:ℝ) < X := by linarith
  have hh' : 2 < (X:ℝ)^t := hh.trans_le (by
    simpa using pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ X) ht)
  have hcard : (Fintype.card (Label t X) : ℝ) = (X:ℝ)^(3*t) := by
    simp [Label, pow_mul]
  rw [hcard, ← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity), one_mul,
    show 4*t = t + 3*t by omega, pow_add]
  exact mul_lt_mul_of_pos_right hh' (by positivity)

theorem detect {t k M R : ℕ} (ht : 1 ≤ t) (_hk : 1 ≤ k) (hM : 1 ≤ M) (hR : 8 ≤ R)
    (θ : Fin t → ℝ)
    (h : ¬ ∃ n : ℕ, 1 ≤ n ∧ n ≤ M ∧ ∀ i, ∃ b : ℤ, |(n : ℝ)^k * θ i - b| ≤ 1 / R) :
    ∃ a : Fin t → ℤ, (∀ i, |a i| ≤ ((8*t*R : ℕ)^4 : ℕ)) ∧
      (1 / ((8*t*R : ℕ) : ℝ)^(8*t^2)) * M ≤
        ‖expSum (fun n => (∑ i, (a i : ℝ) * θ i) * (n : ℝ)^k) M‖ ∧
      ∀ b : ℤ, 1 / (8 * (M : ℝ)^k) ≤ |(∑ i, (a i : ℝ) * θ i) - b| := by
  let X := 8*t*R
  have hX : 2*t < X := by unfold X; nlinarith
  have hRX : R ≤ X := by unfold X; nlinarith
  have hx : 2 < X := by omega
  have hx' : (2:ℝ) < X := by exact_mod_cast hx
  have hp : (0:ℝ) < X := by linarith
  have : NeZero (X^2) := ⟨by exact (pow_pos (by omega : 0 < X) _).ne'⟩
  obtain ⟨u,v,huv⟩ := detect_pair (k := k) (tag hX) (form θ) hM (by positivity)
    (label_bound ht hx) (fun n hn hnm => small hX (by omega) hRX θ ((n:ℝ)^k)
      (fun hh => h ⟨n,hn,hnm,hh⟩))
  let a := fun i => ((tag hX u i).val : ℤ) - (tag hX v i).val
  have he : form θ (tag hX u) - form θ (tag hX v) = ∑ i, (a i:ℝ)*θ i := by
    simp only [form, a, Int.cast_sub, Int.cast_natCast, sub_mul, sum_sub_distrib]
  rw [he] at huv
  have hpos : 0 < (1/(X:ℝ)^(4*t))*(M:ℝ) := by positivity
  refine ⟨a, ?_, ?_, separated_of_negative hM (huv.trans_lt (neg_neg_of_pos hpos))⟩
  · intro i
    have hpow : X^3 ≤ X^4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hu := (tag hX u i).isLt
    have hv := (tag hX v i).isLt
    change |((tag hX u i).val : ℤ) - (tag hX v i).val| ≤ (↑(X^4):ℤ)
    rw [abs_le]
    omega
  · have hpow : (X:ℝ)^(4*t) ≤ (X:ℝ)^(8*t^2) :=
      pow_le_pow_right₀ (by linarith) (by nlinarith)
    apply (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hpow)
      (Nat.cast_nonneg M)).trans
    exact (le_neg.mpr huv).trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))

#print axioms detect

end Scales.Upper.Weyl
