import DTransportChildren

/-! Adaptive bridge choices. At each stage average on the surviving endpoints
and retain a single batch for every task. The proof only uses conditional
bounds for the current menus, which were fixed at all earlier stages. -/

noncomputable section
namespace Scales.Double.Transport
open Finset Function Delete
open scoped Classical BigOperators

theorem choose_batch {X R T : Type} [Fintype R] [Nonempty R] [Fintype T] (Y : Finset X)
    (test : X → T → R → Prop) {δ : ℝ} (ht : ∀ y ∈ Y, ∀ a, miss (test y a) ≤ δ) :
    ∃ r, ∃ Z ⊆ Y, (Y.card:ℝ) ≤ Z.card + Y.card * (Fintype.card T * δ) ∧
      ∀ y ∈ Z, ∀ a, test y a r := by
  let P := fun r y => ∀ a, test y a r
  have hm : (𝔼 r, ∑ y ∈ Y, reject (P r y)) ≤ Y.card * (Fintype.card T * δ) := by
    rw [expect_sum_comm]
    simpa [miss,P] using sum_le_sum (s := Y) (fun y hy => miss_all (test y) (ht y hy))
  obtain ⟨r,_,hr⟩ := exists_le_of_expect_le univ_nonempty hm
  let Z := Y.filter (P r)
  refine ⟨r,Z,filter_subset _ _,?_,fun y hy => (mem_filter.mp hy).2⟩
  apply le_trans _ (add_le_add le_rfl hr)
  rw [show (Z.card:ℝ) = ∑ y ∈ Y, if P r y then (1:ℝ) else 0 by simp [Z],
    ← sum_add_distrib]
  have he (y) : (if P r y then (1:ℝ) else 0) + reject (P r y) = 1 := by
    by_cases hy : P r y <;> simp [hy,reject]
  simp [he]

variable {X I G T : Type} [Fintype T] [Fintype I] [Fintype G]
  [DecidableEq I] [DecidableEq G] [AddCommGroup G]
  {k H m J : ℕ} {D : (I → G) → Finset G} {A : Offsets I G k H}
  {b η Q : ℝ} {C₀ : Menu I G} {Z : Finset X}
  {x : T → X → ℕ → I → G} {axis : ℕ → I} {delta : ℕ → Bool → G}

/-- Exact menu history for one shared choice of bridge batches. -/
def History (A : Offsets I G k H) (axis : ℕ → I) (delta : ℕ → Bool → G)
    (C₀ : Menu I G) (C : ℕ → Menu I G) (m s : ℕ) : Prop :=
  C 0 = C₀ ∧ ∀ l < s, ∃ r : Fin m → G, C (l+1) = enlarge A (C l) (axis l) (delta l) r

omit [Fintype G] [Fintype I] in
theorem History.inc {C : ℕ → Menu I G} (hc : History A axis delta C₀ C m J)
    {l : ℕ} (hl : l < J) (i : I) : C l i ⊆ C (l+1) i := by
  obtain ⟨r,hr⟩ := hc.2 l hl
  rw [hr]
  exact enlarge_sub i

omit [Fintype G] [Fintype I] in
theorem History.sub {C : ℕ → Menu I G} (hc : History A axis delta C₀ C m J)
    {l : ℕ} (hl : l ≤ J) (i : I) : C₀ i ⊆ C l i := by
  induction l with
  | zero => rw [hc.1]
  | succ l ih => exact (ih (by omega)).trans (hc.inc hl _)

omit [Fintype G] [Fintype I] in
theorem History.within {C : ℕ → Menu I G} (hc : History A axis delta C₀ C m J)
    {l : ℕ} (hl : l ≤ J) : Within A C₀ (C l) m l := by
  induction l with
  | zero => rw [hc.1]; exact within_zero _ _ _
  | succ l ih =>
    obtain ⟨r,hr⟩ := hc.2 l hl
    rw [hr]
    exact (ih (by omega)).succ

def Success (D : (I → G) → Finset G) (A : Offsets I G k H)
    (b η : ℝ) (J s : ℕ) (C : ℕ → Menu I G) (x : ℕ → I → G) : Prop :=
  (∀ j ≤ J, AllGood D A b η (C s) (x j)) ∧
  ∀ l < s, Recovered D A b (C l) (C (l+1)) (x l) (x (l+1))

theorem batches
    (hb : 1 ≤ b) (hη : 0 ≤ η)
    (hq : ((∏ i, (1 + (C₀ i).card + ell k H ^ 3 + 8*J*m*ell k H) : ℕ):ℝ) ≤ Q)
    (hg : ∀ y ∈ Z, ∀ a j, j ≤ J → AllGood D A b η C₀ (x a y j))
    (hm : ∀ y ∈ Z, ∀ a l, l < J → x a y (l+1) = x a y l ∨
      ∃ u, x a y (l+1) = move (x a y l) (axis l) (delta l u))
    (s : ℕ) (hs : s ≤ J) :
    ∃ C, ∃ Y ⊆ Z, History A axis delta C₀ C m s ∧
      (Z.card:ℝ) ≤ Y.card + Z.card*(s*Fintype.card T*loss J m Q η) ∧
      ∀ y ∈ Y, ∀ a, Success D A b η J s C (x a y) := by
  have hQ : 0 ≤ Q := (Nat.cast_nonneg _).trans hq
  induction s with
  | zero =>
    exact ⟨fun _ => C₀,Z,Subset.rfl,⟨rfl,by simp⟩,by simp,
      fun y hy a => ⟨hg y hy a,by simp⟩⟩
  | succ s ih =>
    obtain ⟨C,Y,hy,hc,hcnt,hgood⟩ := ih (by omega)
    have hsize : ((keys (C s)).card:ℝ) ≤ Q :=
      (Nat.cast_le.mpr ((hc.within le_rfl).count (show s ≤ J by omega))).trans hq
    let New := fun r : Fin m → G => enlarge A (C s) (axis s) (delta s) r
    let test := fun y a r => Recovered D A b (C s) (New r) (x a y s) (x a y (s+1)) ∧
      ∀ j ≤ J, AllGood D A b η (New r) (x a y j)
    obtain ⟨r,U,hu,hu',ht⟩ := choose_batch Y test (δ := loss J m Q η)
      (fun y h a => step_chance hs (x a y) hb hη (hgood y h a).1 (hm y (hy h) a s hs) hsize m)
    let C' := fun t => if t ≤ s then C t else New r
    have he (t : ℕ) (ht : t ≤ s) : C' t = C t := by simp [C',ht]
    have he' : C' (s+1) = New r := by simp [C']
    refine ⟨C',U,hu.trans hy,⟨(he 0 (Nat.zero_le _)).trans hc.1,?_⟩,?_,?_⟩
    · intro l hl
      rw [he l (by omega)]
      by_cases hls : l = s
      · subst l
        exact ⟨r,he'⟩
      · rw [he (l+1) (by omega)]
        exact hc.2 l (by omega)
    · have hle := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card hy) : (Y.card:ℝ) ≤ Z.card)
        (by unfold loss; positivity : 0 ≤ Fintype.card T * loss J m Q η)
      rw [Nat.cast_add,Nat.cast_one]
      linarith
    · intro y h a
      refine ⟨by rw [he']; exact (ht y h a).2,?_⟩
      intro l hl
      rw [he l (by omega)]
      by_cases hls : l = s
      · subst l
        rw [he']
        exact (ht y h a).1
      · rw [he (l+1) (by omega)]
        exact (hgood y (hu h) a).2 l (by omega)

#print axioms batches

end Scales.Double.Transport
