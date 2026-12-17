import BohrData
import Mathlib.Data.Int.Interval

/-! A Bohr set has a large self-overlap for all sufficiently small shifts. -/
noncomputable section
namespace Scales.Upper.BohrGeometry
open Finset LocalAffine
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {ξ ζ : ℝ}
local notation "F" => ZMod p

def close (ξ : ℝ) (x : F) : Prop := ∃ a : ℤ, (a : F) = x ∧ |(a:ℝ)| ≤ ξ*p

def ball (K : Finset F) (ξ : ℝ) : Finset F :=
  univ.filter fun d => ∀ r ∈ K, close ξ (r*d)

theorem mem_ball {K : Finset F} {d : F} :
    d ∈ ball K ξ ↔ ∀ r ∈ K, close ξ (r*d) := by simp [ball]

theorem arc_iff {K : Finset F} {d : F} : d ∈ ball K ξ ↔ Arc K ξ d := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [mem_ball]
  constructor
  · intro h r hr
    obtain ⟨a,ha,ha'⟩ := h r hr
    have hd : (p:ℤ) ∣ ((r*d).val:ℤ) - a := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
        ZMod.natCast_zmod_val, ha, sub_self]
    obtain ⟨u,hu⟩ := hd
    have he : ((r*d).val:ℝ) - a = p*u := by exact_mod_cast hu
    refine ⟨u, ?_⟩
    rw [show (r*d).val / (p:ℝ) - u = (a:ℝ)/p by field_simp; linarith,
      abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact ha'
  · intro h r hr
    obtain ⟨q,hq⟩ := h r hr
    refine ⟨((r*d).val:ℤ) - q*p, by simp, ?_⟩
    push_cast
    rw [show ((r*d).val:ℝ) - q*p = ((r*d).val/(p:ℝ) - q)*p by field_simp,
      abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right hq hp.le

theorem zero_mem (K : Finset F) (hξ : 0 ≤ ξ) : (0:F) ∈ ball K ξ := by
  exact mem_ball.mpr fun _ _ => ⟨0,by simp,by simp [mul_nonneg hξ (Nat.cast_nonneg p)]⟩

private theorem unit {v : F} (hv : v ≠ 0) : IsUnit v := by
  have hc : Nat.Coprime v.val p := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr
    intro h
    exact hv ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _)))
  have hu := (ZMod.isUnit_iff_coprime v.val p).mpr hc
  rwa [ZMod.natCast_zmod_val] at hu

/-- For one nonzero frequency, every lost point has a representative
in an integer interval with at most the length of the translation. -/
theorem single_loss (r c : F) (hc : close ζ (r*c)) :
    ((univ.filter (fun d : F => close ξ (r*d) ∧ ¬ close ξ (r*(d+c)))).card : ℝ)
      ≤ ζ*p := by
  obtain ⟨j,hj,hj'⟩ := hc
  by_cases hr : r = 0
  · simp only [hr, zero_mul, and_not_self, filter_false, card_empty, Nat.cast_zero]
    exact (abs_nonneg _).trans hj'
  let n := ⌊ξ*(p:ℝ)⌋
  let I := if 0 ≤ j then Ioc (n-j) n else Ico (-n) (-n-j)
  have hi : (I.card : ℝ) ≤ ζ*p := by
    have h : (I.card:ℤ) = |j| := by
      unfold I
      split
      next h => rw [abs_of_nonneg h, Int.card_Ioc]; omega
      next h => rw [abs_of_neg (lt_of_not_ge h), Int.card_Ico]; omega
    have he : (I.card:ℝ) = |(j:ℝ)| := by exact_mod_cast h
    exact he.le.trans hj'
  let E := univ.filter (fun d : F => close ξ (r*d) ∧ ¬ close ξ (r*(d+c)))
  have hs : E ⊆ I.image (fun a : ℤ => r⁻¹*(a:F)) := by
    intro d hd
    obtain ⟨⟨a,ha,ha'⟩,hh⟩ := (mem_filter.mp hd).2
    have hn : |a| ≤ n := Int.le_floor.mpr (by simpa using ha')
    have hn' : ¬ |a+j| ≤ n := by
      intro h
      apply hh
      refine ⟨a+j,by rw [Int.cast_add,ha,hj,mul_add],?_⟩
      simpa using (Int.le_floor.mp h : ((|a+j| : ℤ):ℝ) ≤ ξ*p)
    refine mem_image.mpr ⟨a,?_,?_⟩
    · unfold I
      rw [abs_le] at hn hn'
      split <;> simp only [mem_Ioc,mem_Ico] <;> omega
    · rw [ha, ← mul_assoc, ZMod.inv_mul_of_unit _ (unit hr),one_mul]
  exact le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)) hi

theorem loss {K : Finset F} {c : F} (hc : c ∈ ball K ζ) :
    ((lost (ball K ξ) (ball K ξ) c).card : ℝ) ≤ K.card * (ζ*p) := by
  let E := fun r => univ.filter (fun d : F => close ξ (r*d) ∧ ¬ close ξ (r*(d+c)))
  have hs : lost (ball K ξ) (ball K ξ) c ⊆ K.biUnion E := by
    intro d hd
    obtain ⟨hd',hn⟩ := mem_filter.mp hd
    rw [mem_ball] at hn
    push Not at hn
    obtain ⟨r,hr,hn⟩ := hn
    exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨mem_univ _,mem_ball.mp hd' _ hr,hn⟩⟩
  apply le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le))
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun r hr => single_loss r c (mem_ball.mp hc r hr)

/-- Partition each circle into N equal cells and subtract one member
of each occupied cell to inject the cell into the Bohr set. -/
theorem size (K : Finset F) {N : ℕ} (hN : 0 < N) (hξ : 1 ≤ ξ*N) :
    p ≤ (ball K ξ).card * N ^ K.card := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let v := fun a : F => (a.val:ℝ)*N/p
  have hv (a : F) : v a < N := by
    unfold v
    rw [div_lt_iff₀ hp, mul_comm (N:ℝ)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast ZMod.val_lt a) hn
  let cell := fun a : F => (⟨⌊v a⌋₊, Nat.floor_lt (by unfold v; positivity) |>.mpr (hv a)⟩ : Fin N)
  let label := fun d : F => fun r : ↥K => cell (r.val*d)
  have he (a b : F) (h : cell a = cell b) :
      close ξ (a-b) := by
    have hfl : ⌊v a⌋₊ = ⌊v b⌋₊ := congrArg Fin.val h
    have h1 : |v a - v b| ≤ 1 := by
      have h1 := Nat.floor_le (show 0 ≤ v a by unfold v; positivity)
      have h2 := Nat.lt_floor_add_one (v a)
      rw [hfl] at h1 h2
      have h3 := Nat.floor_le (show 0 ≤ v b by unfold v; positivity)
      have h4 := Nat.lt_floor_add_one (v b)
      exact abs_le.mpr (by constructor <;> linarith only [h1,h2,h3,h4])
    refine ⟨(a.val:ℤ)-b.val,by simp,?_⟩
    push_cast
    unfold v at h1
    rw [← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos hn, abs_of_pos hp,
      div_le_iff₀ hp] at h1
    apply le_of_mul_le_mul_right _ hn
    linarith only [h1,mul_le_mul_of_nonneg_right hξ hp.le]
  have hs : (univ : Finset F).card ≤ (ball K ξ).card *
      (univ : Finset (↥K → Fin N)).card := by
    apply card_le_mul_card_image_of_maps_to (f := label) (fun _ _ => mem_univ _)
    intro l _
    by_cases h : ∃ d, label d = l
    · obtain ⟨d,hd⟩ := h
      apply card_le_card_of_injOn (fun e => e-d)
      · intro e he'
        have hl := (mem_filter.mp he').2.trans hd.symm
        apply mem_ball.mpr
        intro r hr
        rw [mul_sub]
        exact he _ _ (congrFun hl ⟨r,hr⟩)
      · exact fun _ _ _ _ h' => by simpa using h'
    · push Not at h
      simp [h]
  simpa only [card_univ,ZMod.card,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using hs

theorem overlap (K : Finset F) {N : ℕ} (hN : 0 < N) (hξ : 1 ≤ ξ*N)
    (hζ : 0 ≤ ζ) (hsmall : 8 * K.card * ζ * (N:ℝ)^K.card ≤ 1) :
    Overlap (ball K ξ) (ball K ζ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hx : 0 ≤ ξ := nonneg_of_mul_nonneg_left (zero_le_one.trans hξ) hn
  refine ⟨⟨0,zero_mem K hx⟩,zero_mem K hζ,?_⟩
  intro c hc
  have hs : (p:ℝ) ≤ (ball K ξ).card * (N:ℝ)^K.card := by exact_mod_cast size K hN hξ
  have hh : 8 * ((lost (ball K ξ) (ball K ξ) c).card:ℝ) ≤ (ball K ξ).card := by
    apply le_of_mul_le_mul_right _ (pow_pos hn K.card)
    have hu := mul_le_mul_of_nonneg_right (loss (ξ:=ξ) hc) (pow_pos hn K.card).le
    linarith only [hs,hu,mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α:=ℝ) p)]
  exact_mod_cast hh

#print axioms single_loss
#print axioms size
#print axioms overlap

end Scales.Upper.BohrGeometry
