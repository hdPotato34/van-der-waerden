import DTransferBox
import DTransferStage

/-! A single ordinary subbox suffices for an arbitrary bounded payoff.
A penalty on failed inputs absorbs the discarded fraction under pruning. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Transport Transport.Walk
open scoped Classical BigOperators

variable {p n N U e : ℕ} [NeZero N] [NeZero U] {a γ : ℝ} {g : (Fin n → ZMod p) → ℝ}
    {o : Fin n → ZMod p} {v : ℕ} {E Z : Finset (Index N n)}

theorem mean_omitted {X : Type} [Fintype X] (s : Finset X) :
    (𝔼 x, bit (x ∉ s)) = (omitted s:ℝ)/Fintype.card X := by
  have he (x : X) : bit (x ∉ s) = bit (x ∈ univ \ s) := by simp
  simp only [he,mean_mem,density,omitted]

theorem payoff_mean (E : Finset (Index N n)) :
    payoff g o v E a = 𝔼 x, (g (physical o v x) - a * bit (x ∉ E)) := by
  rw [payoff,expect_sub_distrib,← mul_expect,mean_omitted, mul_div_assoc]

theorem payoff_change {b : ℝ} 
    (hl : a*(omitted Z) ≤ b*(omitted E) + γ*Fintype.card (Index N n)) :
    payoff g o v E b ≤ payoff g o v Z a + γ := by
  have hh := (div_le_div_of_nonneg_right hl (pos_card (Index N n)).le)
  rw [add_div, mul_div_cancel_right₀ _ (pos_card _).ne'] at hh
  unfold payoff
  linarith

/-- Choose an origin and keep the pullback of the good set Z. -/
theorem subbox (ha : 2 ≤ a) (hg : ∀ x, |g x| ≤ 1)
    (he : e*U ≤ N) (he' : 1 ≤ e) (ht : n*(e:ℝ)*U ≤ γ*N) (hγ : 0 ≤ γ)
    (hZ : (omitted Z:ℝ) ≤ 100*n*omitted E + 2*γ*Fintype.card (Index N n)) (o : Fin n → ZMod p)
    (v : ℕ) :
    ∃ (l : Index N n) (Y : Finset (Index U n)), Plain U e l ∧
      (∀ z ∈ Y, embed l e z ∈ Z) ∧
      payoff g o v E (100*n*a) ≤ payoff g (origin o v l) (v*e) Y a + 4*a*γ := by
  have ha' : 0 ≤ a := by linarith
  let f := fun x => g (physical o v x) - a * bit (x ∉ Z)
  have h1 (x : Index N n) : -(1+a) ≤ f x := by
    unfold f
    linarith [(abs_le.mp (hg (physical o v x))).1,
      mul_le_mul_of_nonneg_left (bit_le (x ∉ Z)) ha']
  have h2 (x : Index N n) : f x ≤ 1 := by
    unfold f
    linarith [(abs_le.mp (hg (physical o v x))).2,mul_nonneg ha' (bit_nn (x ∉ Z))]
  obtain ⟨l,hl,hh⟩ := choose_origin he ht (by linarith : 0 ≤ 1+a) f h1 h2
  let Y := univ.filter fun z : Index U n => embed l e z ∈ Z
  refine ⟨l,Y,hl,fun z hz => (mem_filter.mp hz).2,?_⟩
  have hv : payoff g (origin o v l) (v*e) Y a = 𝔼 z : Index U n, f (embed l e z) := by
    rw [payoff_mean]
    apply expect_congr rfl
    intro z _
    rw [hl.physical he']
    simp [Y,f]
  have hcost : a*(omitted Z) ≤ 100*n*a*(omitted E) + 2*a*γ*Fintype.card (Index N n) := by
    linarith [mul_le_mul_of_nonneg_left hZ ha']
  apply (payoff_change hcost).trans
  rw [hv,payoff_mean]
  unfold f at hh ⊢
  linarith [mul_le_mul_of_nonneg_right ha hγ]

theorem payoff_trim (ha : 0 ≤ a) (hl : (E.card:ℝ) ≤ Z.card + γ*Fintype.card (Index N n)) :
    payoff g o v E a ≤ payoff g o v Z a + a*γ := by
  apply payoff_change
  have h : (omitted Z:ℝ) ≤ omitted E + γ*Fintype.card (Index N n) := by
    linarith [omitted_card E,omitted_card Z]
  linarith [mul_le_mul_of_nonneg_left h ha]

#print axioms subbox

end Scales.Double.Transfer
