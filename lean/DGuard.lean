import DGuardRestrict

/-!
# Extraction with short row guards
The paired guard estimate from papers/upper/guards.tex with the exponent 10⁹. The proof gives
a quartic bound on the guard count and retains local differences.
-/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper Admissible MaskRows LocalAffine Finset Real
open scoped Classical BigOperators

variable {n p : ℕ} [Fact p.Prime] {U : ℝ}
local notation "F" => ZMod p

theorem choose_bounded (hu : 8 ≤ U) (hp : U^A0 ≤ (p:ℝ))
    {c : (Fin (n+1) → F) → F → ℂ} (hc : IsAdmissible c)
    (D : Finset (Fin (n+1) → F)) (f : (Fin (n+1) → F) → F)
    (hd : (p:ℝ)^(n+1)/(2*U) ≤ (D.card:ℝ)) (hf : ∀ z ∈ D, 1/U ≤ ‖c z (f z)‖) :
    ∃ (B : ℝ) (W : F → F → ℝ) (S : Finset (Fin n → F)),
      0 < B ∧ 1/B ≤ U^(3*15000) ∧ (∀ x r, 0 ≤ W x r ∧ W x r ≤ 1) ∧
      ZeroModel (masked c W) ∧ B * (p:ℝ)^n ≤ S.card ∧
      ∀ h ∈ S, Mask.retained (X c h) (Mask.onGraph (ψ f h) (w c D f h)) W B := by
  have hp' := (pow_le_pow_right₀ (show 1 ≤ U by linarith only [hu])
    (show exponent ≤ A0 by decide)).trans hp
  obtain ⟨W,S,hW,hc',hS,hr⟩ := MaskChoice.choose_zero hu hp' hc D f hd hf
  have h0 : 0 < U := by linarith only [hu]
  exact ⟨b U,W,S,by unfold b; positivity,mask_scale hu,hW,hc',hS,hr⟩

theorem extract (hu : 8 ≤ U) (hp : U^A0 ≤ (p:ℝ))
    {c : (Fin (n+1) → F) → F → ℂ} (hc : IsAdmissible c)
    (D : Finset (Fin (n+1) → F)) (f : (Fin (n+1) → F) → F)
    (hd : (p:ℝ)^(n+1)/(2*U) ≤ (D.card:ℝ)) (hf : ∀ z ∈ D, 1/U ≤ ‖c z (f z)‖) :
    ∃ T ⊆ D, ∃ (g : (Fin n → F) → F → ℂ) (K : (Fin n → F) → Finset F),
      (p:ℝ)^(n+1)/U^A0 ≤ T.card ∧ IsAdmissible g ∧ ZeroModel g ∧
      ∀ h, ((K h).card:ℝ) ≤ 2^200 * (log U / log 2)^4 ∧
        (∀ ξ ∈ K h, 1/U^A0 ≤ ‖g h ξ‖) ∧
        (∃ φ : F → F, ∀ a a', Fin.cons a h ∈ T → Fin.cons a' h ∈ T →
          Arc (K h) (1/U^A0) (a-a') →
            f (Fin.cons a h)-f (Fin.cons a' h) = φ (a-a')) ∧
        ∀ u v : F, ∀ l : ℕ, 2 ≤ l → Arc (K h) ((1/U^A0)/l) v →
          ∃ a d : F, ∀ j : ℕ, j < l → Fin.cons (u+v*j) h ∈ T →
            f (Fin.cons (u+v*j) h) = a+d*(u+v*j) := by
  obtain ⟨B,W,S,hb,hm,hW,hc',hS,hr⟩ := choose_bounded hu hp hc D f hd hf
  have hsize := (parameters hu hb hm).1
  choose! E K hE hD hA using fun h hh => restrict_row hu hb hm hc D f hW h (hr h hh)
  let T := D.filter (fun z => (fun j : Fin n => z j.succ) ∈ S ∧ z 0 ∈ E ((fun j : Fin n => z j.succ)))
  have ht (x) (h : Fin n → F) : Fin.cons x h ∈ T ↔ h ∈ S ∧ x ∈ E h := by
    simp only [T,mem_filter,Fin.cons_succ,Fin.cons_zero]
    exact ⟨And.right, fun hw => ⟨hD h hw.1 _ hw.2,hw⟩⟩
  have hn : T.card = ∑ h ∈ S, (E h).card := by
    calc
      _ = ∑ z : Fin (n+1) → F, if z ∈ T then (1:ℕ) else 0 := by simp
      _ = ∑ h : Fin n → F, ∑ x, if Fin.cons x h ∈ T then (1:ℕ) else 0 := by
        rw [sum_comm (s := (univ : Finset (Fin n → F))),← Fintype.sum_prod_type']
        symm
        exact Fintype.sum_equiv (Fin.consEquiv (n := n) (fun _ => F)) _ _ fun _ => rfl
      _ = _ := by
        have he : (∑ h ∈ S, (E h).card) = ∑ h, if h ∈ S then (E h).card else 0 := by
          rw [← sum_filter]; simp
        rw [he]
        refine sum_congr rfl fun h _ => ?_
        by_cases hh : h ∈ S <;> simp [ht,hh]
  refine ⟨T,filter_subset _ _,masked c W,fun h => if h ∈ S then K h else ∅,
    ?_,hc'.admissible,hc',?_⟩
  · rw [hn,Nat.cast_sum]
    calc
      _ = (p:ℝ)^(n+1) * (1/U^A0) := by rw [mul_one_div]
      _ ≤ (p:ℝ)^(n+1) * (B^17/8) := mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = (B * (p:ℝ)^n) * (B^16*p/8) := by rw [pow_succ]; ring
      _ ≤ S.card * (B^16*p/8) := mul_le_mul_of_nonneg_right hS (by positivity)
      _ = ∑ _h ∈ S, (B^16*p/8) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun h hh => hE h hh
  · intro h
    by_cases hh : h ∈ S
    · simpa only [Controls,ψ,ht,hh,true_and,ite_true] using hA h hh
    · simpa only [Controls,ψ,ht,hh,false_and,ite_false,notMem_empty] using empty_controls U (masked c W h) (ψ f h)

#print axioms extract

end Scales.Double.Guard
