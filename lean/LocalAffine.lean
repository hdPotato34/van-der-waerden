import Bohr
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

/-! From common increments to affine restrictions on short progressions. -/

noncomputable section
namespace Scales.Upper.LocalAffine
open Finset
open scoped Classical

section Overlap
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def lost (B D : Finset G) (c : G) := B.filter fun d => d+c ∉ D

def Dense (B D : Finset G) : Prop := D ⊆ B ∧ 8*(B \ D).card ≤ B.card

def Overlap (B C : Finset G) : Prop :=
  B.Nonempty ∧ 0 ∈ C ∧ ∀ c ∈ C, 8 * (lost B B c).card ≤ B.card

def Freiman (D : Finset G) (ψ : G → G) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, ∀ u ∈ D, x+y = z+u → ψ x + ψ y = ψ z + ψ u

def AdditiveOn (C : Finset G) (φ : G → G) : Prop :=
  φ 0 = 0 ∧ ∀ x ∈ C, ∀ y ∈ C, x+y ∈ C → φ (x+y) = φ x + φ y

variable {B C D E H : Finset G} {c c' : G} {ψ : G → G}

theorem loss (B D : Finset G) (c : G) :
    (lost B D c).card ≤ (lost B B c).card + (B \ D).card := by
  let S := lost B D c \ lost B B c
  have hs : S.card ≤ (B \ D).card := by
    apply card_le_card_of_injOn (· + c)
    · intro d hd
      obtain ⟨hd₁,hd₂⟩ := mem_sdiff.mp hd
      obtain ⟨hd₀,hout⟩ := mem_filter.mp hd₁
      exact mem_sdiff.mpr ⟨Classical.byContradiction fun hn => hd₂ (mem_filter.mpr ⟨hd₀,hn⟩),hout⟩
    · exact fun _ _ _ _ h => add_right_cancel h
  have he : lost B D c ⊆ lost B B c ∪ S := by
    intro d hd
    by_cases h : d ∈ lost B B c
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hd,h⟩)
  exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_left hs _))

theorem Overlap.three (ho : Overlap B C) (hD : Dense B D)
    (hE : Dense B E) (hH : Dense B H) (hc : c ∈ C) (hc' : c' ∈ C) :
    ∃ d ∈ D, d+c ∈ E ∧ d+c' ∈ H := by
  by_contra hn
  have he : B ⊆ (B \ D) ∪ (lost B E c ∪ lost B H c') := by
    intro d hd
    by_cases h : d ∈ D
    · apply mem_union_right
      by_cases h' : d+c ∈ E
      · exact mem_union_right _ (mem_filter.mpr ⟨hd,fun hh => hn ⟨d,h,h',hh⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hd,h'⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hd,h⟩)
  have hs := (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have h0 := card_pos.mpr ho.1
  have hd := hD.2
  have he' := hE.2
  have hh := hH.2
  have hec := ho.2.2 c hc
  have hhc := ho.2.2 c' hc'
  have hl := loss B E c
  have hl' := loss B H c'
  omega

/-- The difference of a Freiman map depends only on the displacement.
Two simultaneous displacements use one triple intersection. -/
theorem extend (ho : Overlap B C) (hd : Dense B D) (hf : Freiman D ψ) :
    ∃ φ : G → G, AdditiveOn C φ ∧
      ∀ c ∈ C, ∀ d ∈ D, d+c ∈ D → ψ (d+c) - ψ d = φ c := by
  have ex (c : G) (hc : c ∈ C) : ∃ d ∈ D, d+c ∈ D := by
    obtain ⟨d,hd',hc',_⟩ := ho.three hd hd hd hc hc
    exact ⟨d,hd',hc'⟩
  choose! d h₁ h₂ using ex
  let φ := fun c => ψ (d c + c) - ψ (d c)
  have he (c : G) (hc : c ∈ C) (a : G) (ha : a ∈ D) (ha' : a+c ∈ D) :
      ψ (a+c) - ψ a = φ c := by
    exact sub_eq_sub_iff_add_eq_add.mpr (hf _ ha' _ (h₁ c hc) _ (h₂ c hc) _ ha (by abel))
  refine ⟨φ, ⟨by simp [φ], ?_⟩, he⟩
  intro x hx y hy hxy
  obtain ⟨a, ha, hax, haxy⟩ := ho.three hd hd hd hx hxy
  rw [← he _ hxy a ha haxy, ← he _ hx a ha hax,
    ← he _ hy (a+x) hax (by rwa [add_assoc]), add_assoc a]
  abel

end Overlap

section Fibres
variable {G X : Type} [AddCommGroup G] [DecidableEq G] [Fintype X]

/-- The missing mass of a fibre represents the failure symbol. -/
structure Fibres (T : X → G) where
  K : G → X → ℝ
  nn : ∀ s z, 0 ≤ K s z
  unit : ∀ s, ∑ z, K s z ≤ 1
  supp : ∀ s z, K s z ≠ 0 → T z = s

variable {T : X → G} (P : Fibres T) (F : X → G)

def score (s b : G) : ℝ := ∑ z, if F z = b then P.K s z else 0

omit [AddCommGroup G] in
theorem score_bounds (s b : G) : 0 ≤ score P F s b ∧ score P F s b ≤ 1 := by
  constructor
  · exact sum_nonneg fun z _ => by split; exacts [P.nn _ _, le_rfl]
  · apply le_trans _ (P.unit s)
    exact sum_le_sum fun z _ => by split; exacts [le_rfl, P.nn _ _]

omit [AddCommGroup G] in
theorem majority {s b b' : G} (hb : 1/2 < score P F s b) (hb' : 1/2 < score P F s b') :
    b = b' := by
  by_contra h
  have he : score P F s b + score P F s b' ≤ 1 := by
    unfold score
    rw [← sum_add_distrib]
    apply le_trans _ (P.unit s)
    apply sum_le_sum
    intro z _
    by_cases hz : F z = b
    · simp [hz,h]
    · simp [hz]
      split; exacts [le_rfl, P.nn _ _]
  linarith

def good (D : Finset G) (ψ : G → G) (y : X) : Finset G :=
  D.filter fun d => 1/2 < score P F (T y+d) (F y + ψ d)

def Agrees (W : Finset X) (T F : X → G) (C : Finset G) (φ : G → G) : Prop :=
  ∀ y ∈ W, ∀ z ∈ W, T y - T z ∈ C → F y - F z = φ (T y - T z)

theorem differences {B C D : Finset G} {ψ : G → G} {W : Finset X}
    (ho : Overlap B C) (hd : Dense B D) (hf : Freiman D ψ)
    (hw : ∀ y ∈ W, Dense B (good P F D ψ y)) :
    ∃ φ : G → G, AdditiveOn C φ ∧ Agrees W T F C φ := by
  obtain ⟨φ,ha,hdiff⟩ := extend ho hd hf
  refine ⟨φ,ha,?_⟩
  intro y hy z hz hc
  obtain ⟨d,hy',hz',_⟩ := ho.three (hw y hy) (hw z hz) hd hc hc
  obtain ⟨h1,h2⟩ := mem_filter.mp hy'
  obtain ⟨h3,h4⟩ := mem_filter.mp hz'
  rw [show T z + (d + (T y - T z)) = T y + d by abel] at h4
  rw [← hdiff _ hc d h1 h3]
  exact sub_eq_sub_iff_add_eq_add.mpr ((majority P F h2 h4).trans (add_comm _ _))

end Fibres

section Slice
variable {G X U : Type} [AddCommGroup G] [Fintype U] [Fintype X]
    [DecidableEq X] [DecidableEq U]

/-- The other three coordinates can be treated as a single variable.
Zero-weight first coordinates are discarded. -/
theorem slice (Y : X → ℝ) (R : U → ℝ) (hY : ∀ y, 0 ≤ Y y)
    (hR : ∀ u, 0 ≤ R u) (hR' : 0 < ∑ u, R u) (W : Finset (X × U))
    {b : ℝ} (hW : b * (∑ u, R u) ≤ ∑ x ∈ W, Y x.1 * R x.2) :
    ∃ (S : Finset X) (u : U), b ≤ ∑ y ∈ S, Y y ∧ ∀ y ∈ S, 0 < Y y ∧ (y,u) ∈ W := by
  let S := fun u => univ.filter (fun y => 0 < Y y ∧ (y,u) ∈ W)
  have he : (∑ x ∈ W, Y x.1 * R x.2) = ∑ u, (∑ y ∈ S u, Y y) * R u := by
    have he' : W = univ.filter (fun x => x ∈ W) := by ext; simp
    conv_lhs => rw [he', sum_filter, Fintype.sum_prod_type, sum_comm]
    apply sum_congr rfl
    intro u _
    unfold S
    rw [sum_mul, sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases hy : 0 < Y y
    · simp [hy]
    · simp [le_antisymm (le_of_not_gt hy) (hY y)]
  have hex : ∃ u, b ≤ ∑ y ∈ S u, Y y := by
    by_contra! hn
    have hp : ∃ u, 0 < R u := by
      by_contra! h
      exact (not_le.mpr hR') (sum_nonpos fun i _ => h i)
    obtain ⟨u,hu⟩ := hp
    rw [he, mul_sum] at hW
    exact hW.not_gt (sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (hn i).le (hR i))
      ⟨u, mem_univ _, mul_lt_mul_of_pos_right (hn u) hu⟩)
  obtain ⟨u,hu⟩ := hex
  exact ⟨S u,u,hu,fun y hy => (mem_filter.mp hy).2⟩

omit [Fintype U] [Fintype X] [DecidableEq X] [DecidableEq U] in
theorem cancel {W : Finset (X × U)} {S : Finset X} {C : Finset G} {φ : G → G}
    {t f : X → G} {t' f' : U → G}
    (hw : Agrees W (fun x => t x.1 + t' x.2) (fun x => f x.1 + f' x.2) C φ)
    (u : U) (hs : ∀ y ∈ S, (y,u) ∈ W) : Agrees S t f C φ := by
  intro y hy z hz hc
  have he := hw (y,u) (hs y hy) (z,u) (hs z hz)
  simpa only [add_sub_add_right_eq_sub] using he (by simpa using hc)

end Slice

section Progression
variable {p : ℕ} [Fact p.Prime] {C : Finset (ZMod p)} {φ : ZMod p → ZMod p}
  {X : Type} {t f : X → ZMod p} {S : Finset X}

def Arc (K : Finset (ZMod p)) (ζ : ℝ) (d : ZMod p) : Prop :=
  ∀ r ∈ K, ∃ q : ℤ, |((r*d).val : ℝ)/p - q| ≤ ζ

theorem multiples {K : Finset (ZMod p)} {v : ZMod p} {ζ : ℝ} {l : ℕ}
    (hζ : 0 ≤ ζ) (hv : Arc K (ζ/l) v) {j : ℕ} (hj : j < l) :
    Arc K ζ (v*j) := by
  intro r hr
  obtain ⟨q,hq⟩ := hv r hr
  let a := (r*v).val
  refine ⟨q*j - ((a*j/p : ℕ) : ℤ), ?_⟩
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have he : (r*(v*j)).val = (a*j)%p := by
    rw [← mul_assoc, ← ZMod.val_natCast p (a*j), Nat.cast_mul, ZMod.natCast_zmod_val]
  have he' : ((a*j%p:ℕ) : ℝ) + p * ((a*j/p:ℕ) : ℝ) = (a:ℝ)*j := by
    exact_mod_cast Nat.mod_add_div (a*j) p
  rw [he, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    show ((a*j%p:ℕ):ℝ)/p - ((q:ℝ)*j - ((a*j/p:ℕ):ℝ)) =
        ((a:ℝ)/p - q)*j by field_simp; linarith only [he'],
    abs_mul, show |(j:ℝ)| = j from abs_of_nonneg (Nat.cast_nonneg j)]
  have hl : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  exact (mul_le_mul hq (by exact_mod_cast hj.le : (j:ℝ) ≤ l)
    (Nat.cast_nonneg _) (div_nonneg hζ hl.le)).trans_eq (div_mul_cancel₀ _ hl.ne')

private theorem unit {v : ZMod p} (hv : v ≠ 0) : IsUnit v := by
  have hc : Nat.Coprime v.val p := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr
    intro h
    exact hv ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _)))
  have hu := (ZMod.isUnit_iff_coprime v.val p).mpr hc
  rwa [ZMod.natCast_zmod_val] at hu

/-- Local additivity yields one affine formula throughout the progression,
including repeated indices and zero step. -/
theorem progression (ha : AdditiveOn C φ) (hs : Agrees S t f C φ)
    (u v : ZMod p) {l : ℕ} (hl : 2 ≤ l) (hv : ∀ j : ℕ, j < l → v*j ∈ C) :
    ∃ A D : ZMod p, ∀ y ∈ S, ∀ j : ℕ, j < l → t y = u + v*j → f y = A + D*t y := by
  let D := φ v * v⁻¹
  have hd : φ v = D * v := by
    by_cases h : v = 0
    · simp [h,ha.1]
    · unfold D
      rw [mul_assoc, ZMod.inv_mul_of_unit _ (unit h), mul_one]
  have hm (j : ℕ) (hj : j < l) : φ (v*j) = D * (v*j) := by
    induction j with
    | zero => simp [ha.1]
    | succ j ih =>
      have h1 : v ∈ C := by simpa using hv 1 (by omega)
      have h2 := hv (j+1) hj
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one] at h2 ⊢
      rw [ha.2 _ (hv _ (by omega)) _ h1 h2, ih (by omega), mul_add D, ← hd]
  let b := fun y => f y - D*t y
  have he {y z : X} (hy : y ∈ S) (hz : z ∈ S) {i j : ℕ} (hij : i ≤ j) (hj : j < l)
      (hyi : t y = u+v*i) (hzj : t z = u+v*j) : b z = b y := by
    have hdif : t z - t y = v * (j-i:ℕ) := by
      rw [hyi, hzj, Nat.cast_sub hij]
      ring
    have hlt : j-i < l := by omega
    have h := hs z hz y hy (hdif.symm ▸ hv _ hlt)
    rw [hdif, hm _ hlt, ← hdif, mul_sub] at h
    unfold b
    exact sub_eq_sub_iff_sub_eq_sub.mpr h
  by_cases h : ∃ y ∈ S, ∃ i : ℕ, i < l ∧ t y = u+v*i
  · obtain ⟨y,hy,i,hi,hyi⟩ := h
    refine ⟨b y,D,?_⟩
    intro z hz j hj hzj
    apply sub_eq_iff_eq_add.mp
    rcases le_total i j with hij | hji
    · exact he hy hz hij hj hyi hzj
    · exact (he hz hy hji hi hzj hyi).symm
  · exact ⟨0,D,fun y hy i hi he' => False.elim (h ⟨y,hy,i,hi,he'⟩)⟩

end Progression

/-- The prescribed first coordinate gains the stated mass proportion.
The same set works for every short progression. Here U carries the
remaining three entries, R their product weight. -/
theorem prescribed {p : ℕ} [Fact p.Prime] {X U : Type} [Fintype X] [Fintype U]
    [DecidableEq X] [DecidableEq U] {B C D K : Finset (ZMod p)}
    {ψ : ZMod p → ZMod p} {a b L ζ : ℝ}
    (ha : b^4 ≤ a) (hb : 0 < b) (hζ : 0 ≤ ζ)
    (Y : X → ℝ) (R : U → ℝ) (hY : ∀ y, 0 ≤ Y y) (hR : ∀ u, 0 ≤ R u)
    (hR' : 0 < ∑ u, R u) (hY' : b*p ≤ ∑ y, Y y)
    (htot : (∑ y, Y y) * (∑ u, R u) = a*L*p)
    (t f : X → ZMod p) (t' f' : U → ZMod p)
    (P : Fibres (fun x : X × U => t x.1 + t' x.2))
    (ho : Overlap B C) (hC : ∀ d, Arc K ζ d → d ∈ C)
    (hd : Dense B D) (hf : Freiman D ψ) (W : Finset (X × U))
    (hw : ∀ y ∈ W, Dense B (good P (fun x => f x.1 + f' x.2) D ψ y))
    (hmass : a^2*L*p/4 ≤ ∑ x ∈ W, Y x.1 * R x.2) :
    ∃ S : Finset X, b^5*p/4 ≤ ∑ y ∈ S, Y y ∧ (∀ y ∈ S, 0 < Y y) ∧
      ∀ (u v : ZMod p) (l : ℕ), 2 ≤ l → Arc K (ζ/l) v →
        ∃ A D : ZMod p, ∀ y ∈ S, ∀ j : ℕ, j < l → t y = u + v*j → f y = A + D*t y := by
  have hm : b^5*p/4 * (∑ u, R u) ≤ ∑ x ∈ W, Y x.1 * R x.2 := by
    apply le_trans _ hmass
    calc
      _ = b^4 * (b*p) / 4 * (∑ u, R u) := by ring
      _ ≤ a * (∑ y, Y y) / 4 * (∑ u, R u) := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul ha hY' (by positivity) ((pow_nonneg hb.le 4).trans ha))
          (by norm_num)) hR'.le
      _ = a * ((∑ y, Y y) * (∑ u, R u)) / 4 := by ring
      _ = _ := by rw [htot]; ring
  obtain ⟨S,u,hs,hmem⟩ := slice Y R hY hR hR' W hm
  obtain ⟨φ,hφ,hW⟩ := differences P (fun x => f x.1 + f' x.2) ho hd hf hw
  have hag := cancel (t := t) (f := f) (t' := t') (f' := f') hW u
    (fun y hy => (hmem y hy).2)
  refine ⟨S,hs,fun y hy => (hmem y hy).1, ?_⟩
  intro u v l hl hv
  exact progression hφ hag u v hl (fun j hj => hC _ (multiples hζ hv hj))

#print axioms extend
#print axioms differences
#print axioms slice
#print axioms multiples
#print axioms progression
#print axioms prescribed

end Scales.Upper.LocalAffine
