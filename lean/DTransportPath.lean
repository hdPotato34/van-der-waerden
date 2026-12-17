import DTransportRows

/-!
The forward primary and backward auxiliary substitutions of uniform-propagation
§3. Each vertex may use a different finite index type for the auxiliary column.
-/

noncomputable section
namespace Scales.Double.Transport
open Finset
open scoped Classical

variable {I A D G : Type} [Fintype I] [Fintype A] [Fintype D] [AddCommGroup G]

/-- On a successful move, new children in the primary relation are evaluated
at the destination. Only the *old* auxiliary entries need a return relation. -/
def Step (B : ℝ) (k : I → G) (u : A → G) (k' : I → G) (u' : D → G) : Prop :=
  ∃ (M : I → I → ℤ) (H : I → D → ℤ) (T : A → D → ℤ),
    Rows M B ∧ Rows H B ∧ Rows T B ∧ k' = mv M k + mv H u' ∧ u = mv T u'

/-- The same primary matrix acts on both the seed and the initial error. -/
def Rep (b a : ℝ) (k : I → G) (u : A → G) (seed e : I → G) : Prop :=
  ∃ (P : I → I → ℤ) (C : I → A → ℤ),
    Rows P b ∧ Rows C a ∧ k = mv P seed + mv C u + mv P e

variable {b a B : ℝ} {k k' seed e : I → G} {u : A → G} {u' : D → G}

theorem start {C : I → A → ℤ} (hC : Rows C a) (hk : k = seed + mv C u + e) :
    Rep 1 a k u seed e := by
  exact ⟨eye, C, rows_eye, hC, by rwa [mv_eye, mv_eye]⟩

/-- One substitution, with the unrounded bounds. -/
theorem Step.push (h : Step B k u k' u') (hB : 0 ≤ B) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (r : Rep b a k u seed e) : Rep (B*b) (B^2*a+B) k' u' seed e := by
  obtain ⟨M,H,T,hM,hH,hT,hk,hu⟩ := h
  obtain ⟨P,C,hP,hC,hr⟩ := r
  refine ⟨mm M P, mm M (mm C T) + H, hM.mul hP hb, ?_, ?_⟩
  · have h' := (hM.mul (hC.mul hT hB) (mul_nonneg ha hB)).add hH
    rwa [show B^2*a+B = B*(a*B)+B by ring]
  · rw [hk, hr, hu]
    simp only [mv_add, add_mv, mm_mv]
    ac_rfl

private theorem grow {z : ℝ} (hB : 1 ≤ B) (hz : 1 ≤ z) :
    B^2*z+B ≤ z*(3*B^2) := by
  have h1 : B ≤ B^2 := by nlinarith
  have h2 : B^2 ≤ B^2*z := le_mul_of_one_le_right (sq_nonneg _) hz
  nlinarith

/-- All steps along one path, including holds. Neither the size nor the
increase of the auxiliary menu appears in the budgets. -/
theorem along {J : ℕ} {Aux : ℕ → Type} [∀ t, Fintype (Aux t)]
    {K : ℕ → I → G} {U : ∀ t, Aux t → G} {C : I → Aux 0 → ℤ}
    (hB : 1 ≤ B) (ha : 1 ≤ a)
    (hC : Rows C a) (hK : K 0 = seed + mv C (U 0) + e)
    (moves : ∀ t < J, Step B (K t) (U t) (K (t+1)) (U (t+1))) :
    Rep (B^J) (a*(3*B^2)^J) (K J) (U J) seed e := by
  induction J with
  | zero => simpa using start hC hK
  | succ J ih =>
    have hB' : 0 ≤ B := zero_le_one.trans hB
    have hz : 1 ≤ a*(3*B^2)^J :=
      one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ (by nlinarith))
    have q := (moves J (Nat.lt_succ_self _)).push hB' (pow_nonneg hB' J)
      (zero_le_one.trans hz) (ih fun t ht => moves t (Nat.lt_succ_of_lt ht))
    obtain ⟨P,C',hP,hC',hr⟩ := q
    rw [pow_succ' B, pow_succ, ← mul_assoc]
    exact ⟨P,C',hP,hC'.mono (grow hB hz),hr⟩

/-- Equations (8)–(9), for general initial row and phase budgets. -/
theorem terminal {J p : ℕ} {Aux : ℕ → Type} [∀ t, Fintype (Aux t)]
    {K : ℕ → I → ZMod p} {U : ∀ t, Aux t → ZMod p} {C : I → Aux 0 → ℤ}
    {F err : I → ZMod p} {v : ZMod p} {δ : ℝ}
    (hB : 1 ≤ B) (ha : 1 ≤ a) (hδ : 0 ≤ δ)
    (hC : Rows C a) (hK : K 0 = F + mv C (U 0) + err)
    (he : ∀ i, Small v (err i) δ)
    (moves : ∀ t < J, Step B (K t) (U t) (K (t+1)) (U (t+1))) :
    ∃ (P : I → I → ℤ) (C' : I → Aux J → ℤ) (e' : I → ZMod p),
      Rows P (B^J) ∧ Rows C' (a*(3*B^2)^J) ∧ (∀ i, Small v (e' i) (B^J*δ)) ∧
      K J = mv P F + mv C' (U J) + e' := by
  obtain ⟨P,C',hP,hC',hr⟩ := along (K := K) (U := U) hB ha hC hK moves
  exact ⟨P,C',mv P err,hP,hC',hP.small he hδ,hr⟩

end Scales.Double.Transport

#print axioms Scales.Double.Transport.terminal
