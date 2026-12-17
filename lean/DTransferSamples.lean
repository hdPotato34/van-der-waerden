import DTransferCodes
import DTransferPrepare
import DEntAnchorSample

/-! Freeze the paired samples first, then the anchors over every possible
edge description. This order allows later assignments to depend on all of z. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Function Records Transport Transport.Walk
open scoped Classical BigOperators

variable {n N U p v e M K W : ℕ} [NeZero N] [NeZero U]
  {T R : Type} [Fintype T] [Nonempty T] {L B γ β L' : ℝ}
  {Y : Finset (Index U n)} {f : Frame n N p T R} {l : Index N n}
  {P : T → Patch n p N U}

theorem select_samples (h : Reduction n (Fintype.card T) W U M K L B γ β L') (hg : 0 < γ)
    (hp : ∀ a, (P a).Valid (f.f a) (f.A a) e v W β)
    (hu : ∀ z ∈ Y, ∀ a, Usable (f.S a) (commonMin n (Fintype.card T) γ L)
      (P a) (f.src a (embed l e z))) :
    ∃ (r : Draws P M) (V : Finset (Index U n)), V ⊆ Y ∧
      (Y.card:ℝ) ≤ V.card + γ*Fintype.card (Index U n) ∧
      ∀ z ∈ V, ∀ a, ∃ j, Matched (P a) (f.S a) (embed l e z)
        (f.src a (embed l e z)) z (r a j) := by
  let τ := commonMin n (Fintype.card T) γ L
  have ht : 0 < τ := common_pos n L Fintype.card_pos hg
  have hb := h.beta_pos
  have hq := pos_card T
  have hm : 1 ≤ (γ/Fintype.card T)*M*(β/2*τ) := by
    have hh := h.samples
    unfold τ
    field_simp
    linarith
  let test := fun a z => Matched (P a) (f.S a) (embed l e z) (f.src a (embed l e z)) z
  choose r hr using fun a => sample_one Y (test a) (by positivity) (by positivity) hm
    (fun z hz => match_rate (hp a) ht.le _ _ _ (hu z hz a))
  obtain ⟨V,hv,hl,hs⟩ := trim_all Y (fun a z => ∃ j, test a z (r a j)) hr
  rw [mul_div_cancel₀ _ hq.ne'] at hl
  exact ⟨r,V,hv,hl,hs⟩

abbrev AnchorTable (f : Frame n N p T R) (U M K : ℕ) :=
  T × Code f M × Edge n → Fin K → ZMod U

def Test (f : Frame n N p T R) (P : T → Patch n p N U) (r : Draws P M) (l : Index N n)
    (e : ℕ) (x : T × Code f M × Edge n) (z : Index U n) :=
  UsableEdge (f.f x.1) (itinerary P r l x.1 x.2.1) e (coords p z) x.2.2

def Accessible (f : Frame n N p T R) (P : T → Patch n p N U) (r : Draws P M)
    (l : Index N n) (e : ℕ) (A : AnchorTable f U M K) (z : Index U n) :=
  ∀ x, Test f P r l e x z → ∃ j, Test f P r l e x (update z x.2.2.2 (A x j))

omit [Nonempty T] [NeZero N] in
theorem select_anchors (h : Reduction n (Fintype.card T) W U M K L B γ β L') (hg : 0 < γ)
    (hc : (f.labels.card:ℝ) ≤ exp B) (P : T → Patch n p N U) (r : Draws P M)
    (l : Index N n) (e : ℕ) (Y : Finset (Index U n)) :
    ∃ (A : AnchorTable f U M K) (V : Finset (Index U n)), V ⊆ Y ∧
      (Y.card:ℝ) ≤ V.card + γ*Fintype.card (Index U n) ∧ ∀ z ∈ V, Accessible f P r l e A z := by
  obtain ⟨A,ha⟩ := anchors (fun x : T × Code f M × Edge n => x.2.2.2) (Test f P r l e) K
  have hsize : (Fintype.card (T × Code f M × Edge n):ℝ) / ((K:ℝ)+1) ≤ γ := by
    rw [div_le_iff₀ (by positivity),Fintype.card_prod,Fintype.card_prod,card_code,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    push_cast
    have hh := h.anchors
    linarith [mul_le_mul_of_nonneg_left hc
      (by positivity : 0 ≤ (Fintype.card T:ℝ)*M*4^n*2*n)]
  let good := Accessible f P r l e A
  have hl : (𝔼 z, bit (z ∈ Y ∧ ¬good z)) ≤ γ :=
    (expect_le_expect (fun z _ => bit_mono (fun h => h.2))).trans (ha.trans hsize)
  refine ⟨A,Y.filter good,filter_subset _ _,?_,fun _ hz => (mem_filter.mp hz).2⟩
  have ht := (split_filter Y good).trans_le (add_le_add le_rfl hl)
  unfold density at ht
  have hp := pos_card (Index U n)
  field_simp at ht
  linarith

#print axioms select_samples
#print axioms select_anchors
end Scales.Double.Transfer
