import DInitialRun
import DInitialThin
import DInitialPayoff

/-! Choose one global offset family before the first stage. -/
noncomputable section
namespace Scales.Double.Initial
open Transfer Transport Transport.Walk Delete Finset Real
open scoped Classical BigOperators

variable {n p k H r G : ℕ} {B α L Ltop D γ η X : ℝ}
local notation "F" => ZMod p
local notation "Pt" => Fin n → F

def emptyMenu (n p : ℕ) : Menu (Fin n) (ZMod p) := fun _ => ∅

theorem empty_good [NeZero p] {A : (Pt) → Finset F} {a : Offsets (Fin n) F k H}
    {y : Pt} (h : Good A a (Delete.cost r k) η univ y) :
    AllGood A a (Delete.cost r k) η (emptyMenu n p) y := by
  intro w hw
  have hw' : w = root n p := by
    funext i
    cases he : w i with
    | none => rfl
    | some x => exact (notMem_empty x (mem_keys.mp hw i x he)).elim
  subst w
  rw [show free (root n p) = univ by simp [free,root]]
  exact h

theorem cost_ge (hr : 1 ≤ r) (k : ℕ) : 1 ≤ Delete.cost r k :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr)
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))

variable [NeZero p]

theorem origin (x : Pt) : physical 0 (↑(1:ℕ):F) x = x := by
  funext i
  rw [physical_coords]
  simp [coords]

theorem select {A : (Pt) → Finset F}
    (hb : Bounds n p r k H G α B L Ltop D γ η X) (hc : Covers A B)
    (hs : Stable A k) (hr : ∀ x, (A x).card ≤ r) :
    ∃ (d : Base n p k H (Row n r k H)) (Z : Finset (Index p n)),
      d.D = A ∧ d.b = Delete.cost r k ∧ d.η = η ∧ Described d.V L ∧
      (omitted Z:ℝ)/Fintype.card (Index p n) ≤ γ ∧
      ∀ x ∈ Z, AllGood d.D d.A d.b d.η (emptyMenu n p) (physical 0 (↑(1:ℕ):F) x) := by
  let P := fun (a : Offsets (Fin n) F k H) x => Good A a (Delete.cost r k) η univ x
  have hm : (𝔼 a, miss (P a)) ≤ γ := by
    unfold miss
    rw [expect_comm]
    apply expect_le univ_nonempty
    intro x _
    apply le_trans _ hb.chance
    simpa only [card_univ,Fintype.card_fin] using! good_bound hs hr hb.eta hb.eta_le H univ x
  obtain ⟨a,_,ha⟩ := exists_le_of_expect_le univ_nonempty hm
  choose Y hY using fun x => exists_lists (hr x)
  let d : Base n p k H (Row n r k H) := ⟨A,a,Delete.cost r k,η,vector Y a,
    fun _ _ => lists_vector hY,cost_ge hb.rank k⟩
  let Z := univ.filter (P a)
  refine ⟨d,Z,rfl,rfl,rfl,describe_vector hY a hc hb.base hb.base_le ?_,?_,?_⟩
  · rw [card_position,Fintype.card_fin,Fintype.card_fin]
    exact hb.records
  · rw [← miss_omitted]
    exact (miss_mono (fun x hx => mem_filter.mpr ⟨mem_univ _,hx⟩)).trans ha
  · intro x hx
    rw [origin]
    exact empty_good (mem_filter.mp hx).2

#print axioms select
end Scales.Double.Initial
