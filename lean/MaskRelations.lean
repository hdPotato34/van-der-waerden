import MaskFejer

/-! Trial survival for signed tuples and the exceptional relation bound. -/
noncomputable section
namespace Scales.Upper.Mask
open Finset Fourier Selection
open scoped BigOperators ComplexConjugate Classical
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
abbrev Vector := Fin 16 → Freq 16

def dot (d : Vector) (x : Fin 16 → F) := ∑ i, ((d i).val : F) * x i

def prob (x r : Fin 16 → F) := 𝔼 z : F × F, ∏ i, factor z (x i) (r i)

theorem prob_eq (x r : Fin 16 → F) :
    prob x r = contribution (fun d => dot d x = 0 ∧ dot d r = 0) := by
  let ψ (z : F × F) (i : Fin 16) := phase z (x i) (r i)
  have he (d : Vector) (z : F × F) :
      (∏ i, ψ z i (d i)) = χ (z.1 * dot d x + z.2 * dot d r) := by
    simp only [dot, mul_sum, ← sum_add_distrib, χ_sum, ψ, phase]
    apply prod_congr rfl
    intro i _
    congr 1
    ring
  have hc (a : F) (ha : ∀ t, χ (t*a) = 1) : a = 0 := by
    have h := χ_avg a
    by_contra hne
    simp only [ha, Fintype.expect_const, ite_eq_right hne] at h
    exact one_ne_zero h
  have hr : relation ψ = (fun d => dot d x = 0 ∧ dot d r = 0) := by
    funext d
    apply propext
    simp only [relation, he]
    constructor
    · intro h
      exact ⟨hc _ (fun t => by simpa using h (t,0)), hc _ (fun t => by simpa using h (0,t))⟩
    · rintro ⟨h1,h2⟩ z
      simp [h1,h2]
  rw [prob, Fintype.expect_eq_sum_div_card, ← hr]
  exact fourier_average Complex.ofRealHom _ ψ
    (fun z t i d => factor_add z t _ _ d) (fun z i => factor_fourier z _ _)

def base : ℝ := (1/16:ℝ)^16

private def signs : Vector := fun i => ⟨sign i, by
  apply mem_Ioo.mpr
  unfold sign
  split <;> norm_num⟩

theorem prob_good {x r : Fin 16 → F} (hx : signSum x = 0) (hr : signSum r = 0) :
    (3/2) * base ≤ prob x r := by
  rw [prob_eq]
  have hneg (v : Fin 16 → F) : dot (opposite ∘ signs) v = -signSum v := by
    simp only [dot, Function.comp_apply, opposite, signs, Int.cast_neg, neg_mul, sum_neg_distrib,
      signSum]
  have hzero (v : Fin 16 → F) : dot (origin (by decide : 2 ≤ 16)) v = 0 := by
    simp [dot, origin]
  simpa only [base, Nat.cast_ofNat] using gain
    (R := fun d => dot d x = 0 ∧ dot d r = 0) (by decide : 2 ≤ 16) signs
    (fun i => by simp only [signs, sign]; split <;> norm_num)
    ⟨hzero x, hzero r⟩ ⟨hx,hr⟩ ⟨by simp [hneg,hx], by simp [hneg,hr]⟩

def generic (x : Fin 16 → F) := ∀ d : Vector, dot d x = 0 →
  ∀ i, ((d i).val : F) = ((d 0).val : F) * sign i

omit [Fact p.Prime] in
private theorem cast_ne_zero (hp : 16 < p) (d : Freq 16) (hd : (d.val : F) = 0) :
    d.val = 0 := by
  have h : |d.val| < 16 := abs_lt.mpr (mem_Ioo.mp d.property)
  have hz : (d.val.natAbs : F) = 0 := by
    rcases le_total 0 d.val with h | h
    · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg h, hd]
    · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonpos h, Int.cast_neg, hd, neg_zero]
  rw [← Int.natCast_natAbs] at h
  have := ZMod.val_natCast_of_lt (show d.val.natAbs < p by omega)
  rw [hz, ZMod.val_zero] at this
  omega

private theorem unit_of_ne {a : F} (ha : a ≠ 0) : IsUnit a := by
  have hc : a.val.Coprime p := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha)) a.val_lt
  have hu := (ZMod.isUnit_iff_coprime a.val p).mpr hc
  rwa [ZMod.natCast_zmod_val] at hu

theorem prob_bad (hp : 16 < p) {x r : Fin 16 → F} (hx : generic x)
    (hr : signSum r ≠ 0) : prob x r = base := by
  rw [prob_eq]
  have he (d : Vector) : dot d x = 0 ∧ dot d r = 0 ↔ d = origin (by decide : 2 ≤ 16) := by
    constructor
    · rintro ⟨hd,hr'⟩
      have hprop := hx d hd
      have h0 : ((d 0).val : F) * signSum r = 0 := by
        rw [← hr', dot, signSum, mul_sum]
        apply sum_congr rfl
        intro i _
        rw [hprop i, mul_assoc]
      have hz : ((d 0).val : F) = 0 := by
        obtain ⟨u, hu⟩ := unit_of_ne hr
        apply (Units.mulRight u).injective
        change _ * (u:F) = 0 * (u:F)
        rw [hu, h0, zero_mul]
      funext i
      exact Subtype.ext (cast_ne_zero hp (d i) (by rw [hprop i, hz, zero_mul]))
    · rintro rfl
      simp [dot, origin]
  simpa only [base, Nat.cast_ofNat] using baseline (by decide : 2 ≤ 16) he

def exception (x : Fin 16 → F) : ℝ :=
  if signSum x = 0 ∧ ¬ generic x then 1 else 0

private def event (d : Vector) (x : Fin 16 → F) : ℝ :=
  if signSum x = 0 ∧ dot d x = 0 ∧
      (∃ i, ((d i).val : F) ≠ ((d 0).val : F) * sign i) then 1 else 0

private theorem event_bound (d : Vector) :
    (p:ℝ) * (𝔼 x : Fin 16 → F, event d x) ≤ 1 / (p:ℝ) := by
  by_cases hd : ∃ i, ((d i).val : F) ≠ ((d 0).val : F) * sign i
  swap
  · simp only [event, hd, and_false, ite_false, Fintype.expect_const, mul_zero]
    positivity
  obtain ⟨i,hi⟩ := hd
  let v : Fin 16 → F := fun j => (if j = i then 1 else 0) -
    (if j = 0 then (sign i : F) else 0)
  have hv : signSum v = 0 := by
    simp [v, signSum, mul_sub, sum_sub_distrib, mul_ite, sign]
  have hne : dot d v ≠ 0 := by
    simpa [dot, v, mul_sub, sum_sub_distrib, mul_ite, sub_ne_zero] using hi
  have hs (x : Fin 16 → F) (t : F) : dot d (x+t • v) = dot d x + t * dot d v := by
    simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  have he : (𝔼 x : Fin 16 → F, event d x) = 𝔼 x, 𝔼 t : F, event d (x + t • v) := by
    rw [expect_comm]
    exact (Fintype.expect_const _).symm.trans (expect_congr rfl fun t _ =>
      (Fintype.expect_equiv (Equiv.addRight (t • v)) _ (event d) (fun _ => rfl)).symm)
  have ht (x : Fin 16 → F) : (𝔼 t : F, event d (x+t • v)) =
      if signSum x = 0 then 1/(p:ℝ) else 0 := by
    have hex : ∃ j, ((d j).val : F) ≠ ((d 0).val : F) * sign j := ⟨i,hi⟩
    simp only [event, shift, hv, mul_zero, add_zero, hs, hex, and_true]
    by_cases hx : signSum x = 0
    · obtain ⟨u, hu⟩ := unit_of_ne hne
      simp only [hx, true_and, ite_true, add_eq_zero_iff_neg_eq]
      have heq : (𝔼 t : F, if -dot d x = t * dot d v then (1:ℝ) else 0) =
          𝔼 t : F, if -dot d x = t then (1:ℝ) else 0 := by
        rw [← hu]
        exact Fintype.expect_equiv (Units.mulRight u) _ _ fun _ => rfl
      rw [heq, Fintype.expect_eq_sum_div_card, ZMod.card, sum_ite_eq, ite_eq_left (mem_univ _)]
    · simp [hx]
  rw [he]
  simp only [ht]
  exact le_of_eq ((primary_mass (fun _ : F => 1/(p:ℝ))).trans (Fintype.expect_const _))

theorem exception_bound (p : ℕ) [Fact p.Prime] :
    (p:ℝ) * (𝔼 x : Fin 16 → ZMod p, exception x) ≤ 32^16/(p:ℝ) := by
  have he (x : Fin 16 → ZMod p) : exception x ≤ ∑ d, event d x := by
    have hn (d) : 0 ≤ event d x := by unfold event; split <;> norm_num
    unfold exception
    split
    · rename_i h
      obtain ⟨hx,hx'⟩ := h
      unfold generic at hx'
      push Not at hx'
      obtain ⟨d,hd,hne⟩ := hx'
      apply le_trans _ (single_le_sum (fun d _ => hn d) (mem_univ d))
      simp only [event, hx, hd, hne, and_self, ite_true]
      exact le_rfl
    · exact sum_nonneg fun _ _ => hn _
  apply (mul_le_mul_of_nonneg_left (expect_le_expect (s := univ) (fun x _ => he x))
    (Nat.cast_nonneg p)).trans
  rw [expect_sum_comm, mul_sum]
  apply (sum_le_sum (fun d _ => event_bound (p := p) d)).trans
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hcard : Fintype.card (Freq 16) ≤ 32 := by
    rw [Fintype.card_coe, Int.card_Ioo]
    decide
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcard) _

#print axioms prob_good
#print axioms prob_bad
#print axioms exception_bound
end Scales.Upper.Mask
