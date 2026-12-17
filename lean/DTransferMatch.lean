import DTransferReference

/-!
A single trial samples a patch translation and an independent connector.
Pairing these two choices eliminates the need for a first-hit rule.
-/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Transport Transport.Walk Delete
open scoped Classical BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem sample_failure {α ε : ℝ} {m : ℕ} {P : X → Prop} (hα : 0 < α) (hε : 0 < ε)
    (hm : 1 ≤ ε*m*α) (hp : α ≤ 𝔼 x, bit (P x)) :
    miss (fun r : Fin m → X => ∃ j, P (r j)) ≤ ε := by
  have h1 : miss P + (𝔼 x, bit (P x)) = 1 := by
    unfold miss
    rw [← expect_add_distrib]
    have he (x) : reject (P x) + bit (P x) = 1 := by by_cases hx : P x <;> simp [reject,bit,hx]
    simp [he]
  have hn : 0 ≤ miss P := by rw [miss_card]; positivity
  have hle : miss P ≤ 1-α := by linarith
  apply (miss_iid (by linarith) hle m).trans
  apply le_of_mul_le_mul_right _ (show 0 < 1+(m:ℝ)*α by positivity)
  calc
    _ ≤ (1-α)^m*(1+α)^m := mul_le_mul_of_nonneg_left
      (one_add_mul_le_pow (by linarith) _) (pow_nonneg (by linarith) _)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
    _ ≤ _ := by linarith

theorem sample_one {α ε : ℝ} {m : ℕ} (S : Finset Y) (P : Y → X → Prop)
    (hα : 0 < α) (hε : 0 < ε) (hm : 1 ≤ ε*m*α)
    (hp : ∀ y ∈ S, α ≤ 𝔼 x, bit (P y x)) :
    ∃ r : Fin m → X, (𝔼 y, bit (y ∈ S ∧ ¬ ∃ j, P y (r j))) ≤ ε := by
  suffices (𝔼 r : Fin m → X, 𝔼 y, bit (y ∈ S ∧ ¬ ∃ j, P y (r j))) ≤ ε by
    obtain ⟨r,_,hr⟩ := exists_le_of_expect_le univ_nonempty this
    exact ⟨r,hr⟩
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro y _
  by_cases hy : y ∈ S
  · have h := sample_failure hα hε hm (hp y hy)
    apply le_trans _ h
    apply expect_le_expect
    intro r _
    by_cases he : ∃ j, P y (r j)
    · simp only [bit,hy,true_and,reject,he,not_true_eq_false,ite_false,ite_true,le_refl]
    · simp only [bit,hy,true_and,reject,he,not_false_eq_true,ite_false,ite_true,le_refl]
  · simpa [hy,bit] using hε.le

variable {n N U p W v e : ℕ} [NeZero N] {S A : Finset (Index N n)} {R : Type}
    {P : Patch n p N U} {f : Description n p R} {β τ : ℝ}

def Matched (P : Patch n p N U) (S : Finset (Index N n)) (x u : Index N n)
    (z : Index U n) (r : P.Ω × Index N n) :=
  P.hit z r.1 ∧ near S u (x + r.2) ∧ near S (P.point z r.1) (x + r.2)

theorem match_rate (hp : P.Valid f A e v W β) (ht : 0 ≤ τ)
    (x u : Index N n) (z : Index U n) (hu : Usable S τ P u) :
    β/2*τ ≤ 𝔼 r, bit (Matched P S x u z r) := by
  apply (mul_le_mul_of_nonneg_right (usable_hits hp hu z) ht).trans
  rw [expect_mul, ← univ_product_univ,expect_product]
  apply expect_le_expect
  intro ω _
  have he :
      (𝔼 d, bit (Matched P S x u z (ω,d))) =
        bit (P.hit z ω)*common (near S) u (P.point z ω) := by
    simp only [Matched,bit_and, ← mul_expect]
    congr 1
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  rw [he]
  by_cases h : P.hit z ω ∧ τ ≤ common (near S) u (P.point z ω)
  · simp [bit,h.1,h.2]
  · rw [show bit _ = 0 from ite_eq_right h,zero_mul]
    exact mul_nonneg (bit_nn _) (expect_nonneg fun _ _ => mul_nonneg (bit_nn _) (bit_nn _))

#print axioms match_rate
#print axioms sample_one

end Scales.Double.Transfer
