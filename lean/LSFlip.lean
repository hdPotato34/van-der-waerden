import LSSigned
import LSCondition

/-! Conditional counting by independent sign flips. The coefficients in
the randomized sum can have either sign, since a class can contain several
different original signs. -/
noncomputable section
namespace Scales.Convolution
open scoped Classical
open Finset Real Scales.Balance

variable {α β : Type} {ε : ℝ} {D k : ℕ}

/-- Every permutation here preserves the conditioning event. The pointwise
bad fraction in its orbit bounds the bad fraction in the conditioning event. -/
theorem by_involutions {Ω Γ : Type} [DecidableEq Ω] [Fintype Γ] [Nonempty Γ] (S F : Finset Ω)
    (g : Γ → Ω → Ω) (hg : ∀ f, Function.Involutive (g f))
    (hs : ∀ f x, x ∈ S → g f x ∈ S) (q : ℝ)
    (h : ∀ x ∈ S, ((univ.filter (fun f => g f x ∈ F)).card:ℝ) ≤ q * Fintype.card Γ) :
    ((S ∩ F).card:ℝ) ≤ q * S.card := by
  have he (f : Γ) : ∑ x ∈ S, (if g f x ∈ F then (1:ℝ) else 0) = (S ∩ F).card := by
    calc
      _ = ∑ x ∈ S, (if x ∈ F then (1:ℝ) else 0) := by
        exact sum_bij' (fun x _ => g f x) (fun x _ => g f x)
          (hs f) (hs f) (fun x _ => hg f x) (fun x _ => hg f x) (fun _ _ => rfl)
      _ = _ := by
        rw [← sum_filter, filter_mem_eq_inter]
        simp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Fintype.card Γ by positivity)
  calc
    _ = ∑ f : Γ, ∑ x ∈ S, (if g f x ∈ F then (1:ℝ) else 0) := by
      simp only [he, sum_const, card_univ, nsmul_eq_mul,mul_comm]
    _ ≤ ∑ _x ∈ S, q * Fintype.card Γ := by
      rw [sum_comm]
      apply sum_le_sum
      intro x hx
      rw [← sum_filter]
      simpa using h x hx
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

def blockFlip (A : Set α) (c : α → β) (f : β → Bool) (z : α → Bool) (x : α) : Bool :=
  if x ∈ A then (if f (c x) then z x else !(z x)) else z x

theorem blockFlip_inv (A : Set α) (c : α → β) (f : β → Bool) :
    Function.Involutive (blockFlip A c f) := by
  intro z
  funext x
  by_cases h : x ∈ A
  · cases hx : f (c x) <;> simp [blockFlip,h,hx]
  · simp [blockFlip,h]

theorem blockFlip_sign {A : Set α} (c : α → β) (f : β → Bool) (z : α → Bool)
    {x : α} (hx : x ∈ A) :
    Balance.sign (blockFlip A c f z x) = Balance.sign (z x) * Balance.sign (f (c x)) := by
  cases h : f (c x) <;> cases e : z x <;> norm_num [Balance.sign,blockFlip,hx,h,e]

theorem blockFlip_constant (A : Set α) (c : α → β) (w : Fin k → α)
    (hw : ∀ i, w i ∈ A) (hc : ∀ i j, c (w i) = c (w j))
    (f : β → Bool) (z : α → Bool) :
    |score w (blockFlip A c f z)| = |score w z| := by
  cases isEmpty_or_nonempty (Fin k) with
  | inl h => simp [score]
  | inr h =>
    obtain ⟨j⟩ := h
    have hm : score w (blockFlip A c f z) = score w z * Balance.sign (f (c (w j))) := by
      rw [score, score, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [blockFlip_sign c f z (hw i),hc i j]
    rw [hm,abs_mul]
    cases h : f (c (w j)) <;> simp [Balance.sign]

def flipWeight (w : Fin k → α) (c : α → β) (z : α → Bool) (y : β) : ℝ :=
  ∑ i ∈ univ.filter (fun i => c (w i) = y), Balance.sign (z (w i))

theorem flipWeight_le (w : Fin k → α) (c : α → β) (z : α → Bool) (y : β) :
    |flipWeight w c z y| ≤ mult (fun i => c (w i)) y := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs (b : Bool) : |Balance.sign b| = 1 := by cases b <;> simp [Balance.sign]
  simp only [hs, mult, sum_const, nsmul_eq_mul, mul_one, le_refl]

theorem blockFlip_score [Fintype β] (A : Set α) (c : α → β) (w : Fin k → α)
    (hw : ∀ i, w i ∈ A) (f : β → Bool) (z : α → Bool) :
    score w (blockFlip A c f z) = weightedScore (flipWeight w c z) f := by
  unfold score weightedScore
  rw [← sum_fiberwise univ (fun i => c (w i))]
  apply sum_congr rfl
  intro y _
  rw [flipWeight, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [blockFlip_sign c f z (hw i), show c (w i) = y from (mem_filter.mp hi).2]

theorem blockFlip_count [Fintype α] [Fintype β] (A : Set α) (c : α → β) (w : Fin k → α)
    (hw : ∀ i, w i ∈ A) (hR : Repeats D (fun i => c (w i)))
    (hD : 0 < D) (he : 0 < ε)
    (S : Finset (α → Bool)) (hs : ∀ f z, z ∈ S → blockFlip A c f z ∈ S) :
    ((S ∩ bad w ε).card:ℝ) ≤ signTail ε k D * S.card := by
  refine by_involutions (Ω := α → Bool) (Γ := β → Bool) S (bad w ε) (blockFlip A c)
    (blockFlip_inv A c) hs (signTail ε k D) ?_
  intro z _
  have h := weighted_count (flipWeight w c z) (hR.squares (flipWeight_le w c z)) hD he
  simpa only [bad,mem_filter,mem_univ,true_and,blockFlip_score A c w hw,
    Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] using h

end Scales.Convolution
