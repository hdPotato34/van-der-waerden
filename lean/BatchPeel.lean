import Extract

/-! Finite counting lemmas for choosing all the retained frequencies.
The remainder consists of pairs, so selecting a single graph does not
discard any other large coefficient on the same row. -/

noncomputable section
namespace Scales.Upper.Batch
open Finset Admissible
open scoped Classical

theorem peel {X T : Type} (S : Finset X) (stop : Finset X → Prop)
    (good : T → Prop) (captures : T → X → Prop) {w : ℝ} (hw : 0 < w)
    (step : ∀ R ⊆ S, ¬stop R → ∃ t, good t ∧
      ∃ G ⊆ R, w ≤ (G.card:ℝ) ∧ ∀ x ∈ G, captures t x) :
    ∃ R ⊆ S, stop R ∧ ∃ (m : ℕ) (P : Fin m → T),
      (m:ℝ)*w ≤ S.card ∧ (∀ i, good (P i)) ∧
      ∀ x ∈ S, x ∉ R → ∃ i, captures (P i) x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : stop S
    · refine ⟨S,Subset.rfl,h,0,Fin.elim0,by simp,fun i => i.elim0,?_⟩
      exact fun x hx hn => (hn hx).elim
    obtain ⟨t,ht,G,hG,hc,hcap⟩ := step S Subset.rfl h
    have hn : G.Nonempty := card_pos.mp (by exact_mod_cast (hw.trans_le hc))
    have hsub : S \ G ⊆ S := sdiff_subset
    obtain ⟨R,hR,hstop,m,P,hm,hgood,hcover⟩ :=
      ih _ (sdiff_ssubset hG hn) (fun U hu => step U (hu.trans hsub))
    refine ⟨R,hR.trans hsub,hstop,m+1,Fin.cons t P,?_,?_,?_⟩
    · have he : ((S \ G).card:ℝ) + G.card = S.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hG
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (add_le_add hm hc).trans_eq he
    · intro i
      cases i using Fin.cases with
      | zero => simpa using ht
      | succ i => simpa using hgood i
    · intro x hx hnot
      by_cases hg : x ∈ G
      · exact ⟨0,by simpa using hcap x hg⟩
      obtain ⟨i,hi⟩ := hcover x (mem_sdiff.mpr ⟨hx,hg⟩) hnot
      exact ⟨i.succ,by simpa using hi⟩

abbrev Row (p n : ℕ) := Fin n → ZMod p

variable {p n : ℕ} [NeZero p] {U : ℝ}
local notation "F" => ZMod p

def liftBad (bad : F → Finset (Row p n)) : Finset (Row p (n+1)) :=
  univ.biUnion fun x => (bad x).image (fun h => Fin.cons x h)

theorem mem_liftBad (bad : F → Finset (Row p n)) (x : F) (h : Row p n) :
    Fin.cons x h ∈ liftBad bad ↔ h ∈ bad x := by
  constructor
  · intro hm
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp hm
    obtain ⟨z,hz,he⟩ := mem_image.mp hy
    have h0 : y = x := by simpa using congrFun he 0
    have h1 : z = h := by simpa using congrArg Fin.tail he
    rwa [← h0,← h1]
  · intro hn
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨h,hn,rfl⟩⟩

theorem card_liftBad (bad : F → Finset (Row p n))
    (h : ∀ x, ((bad x).card:ℝ) ≤ (p:ℝ)^n/U) :
    ((liftBad bad).card:ℝ) ≤ (p:ℝ)^(n+1)/U := by
  let f : F → Finset (Row p (n+1)) := fun x => (bad x).image (fun h => Fin.cons x h)
  calc
    _ ≤ ∑ x, ((f x).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr (card_biUnion_le (s:=univ) (t:=f))
    _ ≤ ∑ _x : F, (p:ℝ)^n/U := sum_le_sum fun x _ =>
      (Nat.cast_le.mpr (show (f x).card ≤ (bad x).card from card_image_le)).trans (h x)
    _ = _ := by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,← mul_div_assoc,← pow_succ']

def large (c : Row p n → F → ℂ) (U : ℝ) (z : Row p n) :=
  univ.filter fun r => 1/U ≤ ‖c z r‖

theorem card_large {c : Row p n → F → ℂ} (hc : IsAdmissible c)
    (hu : 0 < U) (z : Row p n) : ((large c U z).card:ℝ) ≤ U^2 := by
  have hh : ((large c U z).card:ℝ)*(1/U)^2 ≤ 1 := calc
    _ = ∑ _r ∈ large c U z, (1/U)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ r ∈ large c U z, ‖c z r‖^2 :=
      sum_le_sum fun _ hr => pow_le_pow_left₀ (by positivity) (mem_filter.mp hr).2 _
    _ ≤ ∑ r, ‖c z r‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ 1 := mass hc z
  rwa [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul] at hh

def pairs (c : Row p n → F → ℂ) (U : ℝ) (bad : Finset (Row p n)) :
    Finset (Row p n × F) :=
  (univ \ bad).biUnion fun z => (large c U z).image (fun r => (z,r))

@[simp] theorem mem_pairs {c : Row p n → F → ℂ} {bad : Finset (Row p n)} {z : Row p n} {r : F} :
    (z,r) ∈ pairs c U bad ↔ z ∉ bad ∧ 1/U ≤ ‖c z r‖ := by
  simp [pairs,large]

theorem card_pairs {c : Row p n → F → ℂ} (hc : IsAdmissible c) (hu : 0 < U)
    (bad : Finset (Row p n)) : ((pairs c U bad).card:ℝ) ≤ (p:ℝ)^n*U^2 := by
  let f := fun z => (large c U z).image (fun r => (z,r))
  calc
    _ ≤ ∑ z ∈ univ \ bad, ((f z).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr (card_biUnion_le (s:=univ \ bad) (t:=f))
    _ ≤ ∑ _z ∈ univ \ bad, U^2 := sum_le_sum fun z _ =>
      (Nat.cast_le.mpr (show (f z).card ≤ (large c U z).card from card_image_le)).trans
        (card_large hc hu z)
    _ ≤ ∑ _z : Row p n, U^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => sq_nonneg _
    _ = _ := by simp [Row,ZMod.card]

omit [NeZero p] in
theorem select_graph (R : Finset (Row p n × F)) :
    ∃ f : Row p n → F, ∀ z ∈ R.image Prod.fst, (z, f z) ∈ R := by
  have hh (z : Row p n) (hz : z ∈ R.image Prod.fst) : ∃ r, (z,r) ∈ R := by
    obtain ⟨⟨y,r⟩,hy,rfl⟩ := mem_image.mp hz
    exact ⟨r,hy⟩
  choose! f hf using hh
  exact ⟨f,hf⟩

#print axioms peel
#print axioms card_pairs
#print axioms card_liftBad

end Scales.Upper.Batch
