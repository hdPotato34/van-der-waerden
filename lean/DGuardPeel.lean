import DGuardAxis

/-! Graph peeling retains a covering piece in every direction
for every eligible pair off the residual projection. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper Admissible Finset
open scoped Classical

variable {p n : ℕ} [Fact p.Prime] {U : ℝ}
local notation "F" => ZMod p

theorem peel_count {a U : ℝ} {k : ℕ} (hu : 0 < U) :
    a * U^2 = U^(k+2) * (a/U^k) := by
  rw [pow_add,← mul_div_assoc,eq_div_iff (pow_pos hu k).ne']
  ring

theorem peel_at (i : Fin (n+1)) (hu : 8 ≤ U) (k : ℕ)
    {c : (Fin (n+1) → F) → F → ℂ} (hc : IsAdmissible c)
    (step : ∀ (D : Finset (Fin (n+1) → F)) (f : (Fin (n+1) → F) → F),
      (p:ℝ)^(n+1)/(2*U) ≤ (D.card:ℝ) → (∀ z ∈ D, 1/U ≤ ‖c z (f z)‖) →
      ∃ P : Piece n p, Valid i U P ∧ ZeroModel P.g ∧ P.dom ⊆ D ∧ P.val = f ∧
        (p:ℝ)^(n+1)/U^k ≤ P.dom.card) :
    ∃ (E : Finset (Fin (n+1) → F)) (T : Finset (Piece n p)),
      (E.card:ℝ) < (p:ℝ)^(n+1)/(2*U) ∧ (T.card:ℝ) ≤ U^(k+2) ∧
      (∀ P ∈ T, Valid i U P) ∧
      ∀ x ∉ E, ∀ r, 1/U ≤ ‖c x r‖ → ∃ P ∈ T, x ∈ P.dom ∧ P.val x = r := by
  have h0 : 0 < U := by linarith only [hu]
  have hp' := prime_pos (p := p)
  let stop := fun R : Finset ((Fin (n+1) → F) × F) =>
    ((R.image Prod.fst).card:ℝ) < (p:ℝ)^(n+1)/(2*U)
  let hit := fun (P : Piece n p) (x : (Fin (n+1) → F) × F) =>
    x.1 ∈ P.dom ∧ P.val x.1 = x.2
  let S := Batch.pairs c U ∅
  let w := (p:ℝ)^(n+1)/U^k
  have hw : 0 < w := by unfold w; positivity
  have hs : ∀ R ⊆ S, ¬stop R → ∃ P : Piece n p, Valid i U P ∧
      ∃ G ⊆ R, w ≤ (G.card:ℝ) ∧ ∀ x ∈ G, hit P x := by
    intro R hR hstop
    obtain ⟨f,hf⟩ := Batch.select_graph R
    obtain ⟨P,hP,_,hd,hval,hm⟩ := step _ f (not_lt.mp hstop)
      (fun x hx => (Batch.mem_pairs.mp (hR (hf x hx))).2)
    let g := fun x => (x,f x)
    refine ⟨P,hP,P.dom.image g,?_,?_,?_⟩
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact hf _ (hd hx)
    · rwa [card_image_of_injective _ (show Function.Injective g from
        fun _ _ h => congrArg Prod.fst h)]
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact ⟨hx,congrFun hval _⟩
  generalize hw' : w = W at hw hs
  obtain ⟨R,_,hR,m,P,hm,hvalid,hcover⟩ := Batch.peel S stop (Valid i U) hit (w := W) hw hs
  refine ⟨R.image Prod.fst,univ.image P,hR,?_,?_,?_⟩
  · have ht : ((univ.image P).card:ℝ) ≤ m := by
      exact_mod_cast card_image_le.trans_eq (card_univ.trans (Fintype.card_fin m))
    apply ht.trans
    apply le_of_mul_le_mul_right _ hw
    apply (hm.trans (Batch.card_pairs hc h0 ∅)).trans_eq
    rw [← hw']
    unfold w
    exact peel_count (k := k) h0
  · intro Q hQ
    obtain ⟨j,_,rfl⟩ := mem_image.mp hQ
    exact hvalid j
  · intro x hx r hr
    obtain ⟨j,hj⟩ := hcover (x,r) (Batch.mem_pairs.mpr ⟨notMem_empty _,hr⟩)
      (fun h => hx (mem_image_of_mem _ h))
    exact ⟨P j,mem_image_of_mem _ (mem_univ _),hj⟩

theorem peel (i : Fin (n+1)) (hu : 8 ≤ U) (hp : U^A0 ≤ (p:ℝ))
    {c : (Fin (n+1) → F) → F → ℂ} (hc : IsAdmissible c) :
    ∃ (E : Finset (Fin (n+1) → F)) (T : Finset (Piece n p)),
      (E.card:ℝ) < (p:ℝ)^(n+1)/(2*U) ∧ (T.card:ℝ) ≤ U^(A0+2) ∧
      (∀ P ∈ T, Valid i U P) ∧
      ∀ x ∉ E, ∀ r, 1/U ≤ ‖c x r‖ → ∃ P ∈ T, x ∈ P.dom ∧ P.val x = r :=
  peel_at i hu A0 hc (extract_axis i hu hp hc)

#print axioms peel
end Scales.Double.Guard
