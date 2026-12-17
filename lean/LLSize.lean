import LLNode

/-! Initial separation, propagation, and elimination of small exponents. -/
noncomputable section
namespace Scales.Convolution.Lift
open Polynomial Finset

variable {G : Type} {k d B H s r : ℕ} {J : Finset (Fin k)} {y : Fin k → G → ℝ}

theorem Node.upper (q : Node J y d B H) (hB : 1 < B) (hs : s+2 ≤ H) (i : G) :
    |q.z i| * (B:ℝ)^s < 1 := by
  have h1 : (1:ℝ) < B := by exact_mod_cast hB
  have h0 : (0:ℝ) < B := by linarith
  refine (mul_le_mul_of_nonneg_right (q.small i) (by positivity : (0:ℝ) ≤ (B:ℝ)^s)).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity), one_mul, mul_comm, ← pow_succ]
  exact pow_lt_pow_right₀ h1 (by omega)

private theorem Node.affine (q : Node J y 1 B H) (j : Fin k) (hj : j ∈ J) (i : G) :
    y j i = (q.P i).coeff 0 + q.z i * (j.val:ℝ) := by
  rw [← q.val j hj i, eval_eq_sum_range' (show (q.P i).natDegree < 2 from
    Nat.lt_succ_of_le (q.deg i))]
  simp [sum_range_succ, Node.z]

theorem Node.initial (q : Node J y 1 B H) (hJ : 1 < J.card)
    (hk : 2 ≤ k) (hB : k ≤ B) (hs : 0 < s)
    (hsep : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → ∃ i, 1 / (2*(B:ℝ)^s) ≤ |y j i - y l i|) :
    ∃ i, 1 ≤ |q.z i| * (B:ℝ)^(3*s) := by
  obtain ⟨j,hj,l,hl,hjl⟩ := one_lt_card.mp hJ
  obtain ⟨i,hi⟩ := hsep j hj l hl hjl
  have h2 : (2:ℝ) ≤ B := by exact_mod_cast (hk.trans hB)
  have h0 : (0:ℝ) < B := by linarith
  have h1 : (1:ℝ) ≤ B := by linarith
  have hx : |(j.val:ℝ) - l.val| ≤ (B:ℝ) := by
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (by positivity)).trans (by exact_mod_cast j.isLt.le.trans hB),
       (sub_le_self _ (by positivity)).trans (by exact_mod_cast l.isLt.le.trans hB)⟩
  rw [q.affine j hj i, q.affine l hl i, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    div_le_iff₀ (by positivity), mul_assoc] at hi
  refine ⟨i, hi.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))⟩
  calc
    _ ≤ (B:ℝ) * (B*(B:ℝ)^s) := by
      exact mul_le_mul hx (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity) h0.le
    _ = (B:ℝ)^(s+2) := by ring
    _ ≤ _ := pow_le_pow_right₀ h1 (by omega)

theorem lower_mono (hB : 1 < B) (hs : s ≤ r) {z : G → ℝ}
    (hh : ∃ i, 1 ≤ |z i| * (B:ℝ)^(3*s)) : ∃ i, 1 ≤ |z i| * (B:ℝ)^(3*r) := by
  obtain ⟨i,hi⟩ := hh
  exact ⟨i,hi.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hB.le) (by omega)) (abs_nonneg _))⟩

theorem Node.transfer [AddCommGroup G] [Fintype G]
    (q : Node J y d B H) (hk : 2 ≤ k) (hd : 1 ≤ d) {b : ℕ} (hdb : 2*d ≤ b)
    (hB : k^(100*b^2) ≤ B) (hH : 2 ≤ H) (hJ : 2*d < J.card)
    (T : G → ℤ)
    (hr : ∀ j ∈ J, ∀ l ∈ J,
      record B H (child T (y j)) = record B H (child T (y l)))
    (x : G) (hl : 1 ≤ quad T q.z x * (B:ℝ)^(3*s)) (hu : quad T q.z x * (B:ℝ)^2 ≤ 2) :
    ∃ p : Node J (fun j => child T (y j)) (2*d) B H,
      (∀ i, quad T q.z i = 0 → p.z i = 0) ∧
      1 ≤ |p.z x| * (B:ℝ)^(3*s) := by
  obtain ⟨p,hp⟩ := q.next hk hd hdb hB hH hJ T hr
  refine ⟨p, fun i hi => (hp i (by rw [hi, abs_zero]; positivity)).trans hi, ?_⟩
  have h0 := base_ge (by omega : 1 ≤ b) hB
  have hb : 0 < B := by omega
  have hv : 0 < quad T q.z x :=
    pos_of_mul_pos_left (zero_lt_one.trans_le hl) (by positivity)
  rw [hp x (by rw [abs_of_pos hv]; exact (le_div_iff₀ (by positivity)).mpr hu), abs_of_pos hv]
  exact hl

end Scales.Convolution.Lift
