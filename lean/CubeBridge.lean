import UpperBudget
import CubeApprox
import Dualize

/-! From approximation of means of mixed cubes to ordinary van der Waerden numbers. -/
noncomputable section
namespace Scales.Upper.CubeBridge
open Real Finset PrimePartition IntervalStep UpperBudget CubeApprox
open scoped BigOperators

def multiplier (s : ℕ) (ε : ℝ) := (2 / (ε/2)) ^ (2 ^ s : ℕ)
def accuracy (s : ℕ) (ε : ℝ) := (ε/2) / multiplier s ε

theorem accuracy_bounds {ε : ℝ} (s : ℕ) (he : 0 < ε) (he' : ε ≤ 1) :
    0 < accuracy s ε ∧ accuracy s ε ≤ 1 := by
  have hm : 1 ≤ multiplier s ε := one_le_pow₀ ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hm' : 0 < multiplier s ε := by linarith
  unfold accuracy
  exact ⟨by positivity, (div_le_one hm').mpr (by linarith)⟩

theorem auxiliary (s : ℕ) : (s+3)*s + 1 + (1 + 2 * 2^s) ≤ exponent 4 (s+1) := by
  have h := Nat.lt_two_pow_self (n:=s)
  have hh : 1 ≤ 2^s := by omega
  calc
    _ ≤ (4*2^s)*2^s + 1 + (1+2*2^s) := by gcongr; omega
    _ ≤ 8 * (2^s)^2 := by nlinarith
    _ = 2^(3+s*2) := by rw [pow_add, pow_mul]; norm_num
    _ ≤ exponent 4 (s+1) := Nat.pow_le_pow_right (by decide) (by omega)

theorem cost_bound (C s : ℕ) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    bound C s 1 (accuracy s ε) ≤ cost (C+4) (s+1) ε := by
  let z := 2 / ε
  have hz : 2 ≤ z := (le_div_iff₀ he).mpr (by linarith)
  have hz1 : 1 ≤ z := by linarith
  have hm : 0 < multiplier s ε := by unfold multiplier; positivity
  have hB : 8*(s:ℝ) ≤ z^(s+3) := calc
    _ ≤ 8 * (2:ℝ)^s := mul_le_mul_of_nonneg_left
      (by exact_mod_cast (Nat.lt_two_pow_self (n:=s)).le) (by norm_num)
    _ = 2^(s+3) := by rw [pow_add]; ring
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hz _
  have hM : multiplier s ε ≤ z^(2*2^s) := by
    rw [multiplier, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [show 2 / (ε / 2) = 2 * z by unfold z; ring, sq]
    exact mul_le_mul_of_nonneg_right hz (by linarith)
  have hb : base s 1 (accuracy s ε) ≤ z^exponent 4 (s+1) := by
    calc
      _ = ((8*(s:ℝ))^s * 2) * (z * multiplier s ε) := by
        unfold base accuracy z
        push_cast
        field_simp
      _ ≤ ((z^(s+3))^s * z) * (z * z^(2*2^s)) := by gcongr
      _ = z ^ ((s+3)*s + 1 + (1 + 2*2^s)) := by
        rw [pow_add z ((s+3)*s+1), pow_add z ((s+3)*s), pow_add z 1, pow_mul z (s+3), pow_one]
      _ ≤ _ := pow_le_pow_right₀ hz1 (auxiliary s)
  have hacc := (accuracy_bounds s he he').1
  calc
    _ ≤ (z^exponent 4 (s+1))^exponent C (s+1) :=
      pow_le_pow_left₀ (by unfold base; positivity) hb _
    _ = _ := by
      rw [← pow_mul, cost, exponent, exponent, exponent, ← pow_add]
      rw [show 4*(s+1)+C*(s+1)=(C+4)*(s+1) by ring]

theorem single {C : ℕ} (h : AllStages C) : SingleTest (C+4) := by
  intro s p hp ε hs he he' hsize V hv ht
  let M := multiplier s ε
  let η := accuracy s ε
  have hM : 0 < M := by unfold M multiplier; positivity
  have hacc := accuracy_bounds s he he'
  have hcost := cost_bound C s he he'
  have hhalf : 0 < ε/2 := by positivity
  obtain ⟨g,hg,he1⟩ := Dualize.approximate hs hhalf (by linarith) V hv ht
  rw [Dualize.error_eq] at he1
  let f : Unit → (Fin s → Bool) → ZMod p → ℂ := fun _ _ t => (g t : ℂ)
  have hf : ∀ i ω t, ‖f i ω t‖ ≤ 1 := by
    intro i ω t
    simpa [f] using hg t
  have hl : bound C s (Fintype.card Unit) η ≤ log p := by
    simpa only [Fintype.card_unit] using hcost.trans hsize
  obtain ⟨P,hP⟩ := h s hs p Unit η hacc.1 hacc.2 hl f hf
  simp only [Fintype.expect_const, f] at hP
  have hB : 0 < bound C s (Fintype.card Unit) η :=
    zero_lt_one.trans_le (bound_ge C hs Fintype.card_pos hacc.1 hacc.2)
  have hh : bound C s (Fintype.card Unit) η ≤ cost (C+4) (s+1) ε := by
    simpa only [Fintype.card_unit] using hcost
  refine ⟨P.m,P.label,fun a => M * (P.value a).re,P.ordinary,
    count_mono (by positivity) hB hh P.count,?_⟩
  let u := CubeDefs.mixed (n:=s) (fun _ (t:ZMod p) => (g t : ℂ))
  have hc (t : ZMod p) :
      |V t - M * (P.eval t).re| ≤ ‖(V t : ℂ) - (M:ℂ) * u t‖ + M * ‖u t - P.eval t‖ := by
    have ha := Complex.abs_re_le_norm ((V t:ℂ) - (M:ℂ) * P.eval t)
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul] at ha
    apply ha.trans
    have hb := dist_triangle ((V t):ℂ) ((M:ℂ) * u t) ((M:ℂ) * P.eval t)
    simp only [dist_eq_norm] at hb
    rwa [← mul_sub, norm_mul, Complex.norm_of_nonneg hM.le] at hb
  apply (expect_le_expect (s:=univ) (fun t _ => hc t)).trans
  rw [expect_add_distrib, ← mul_expect]
  have hu : (𝔼 t, ‖u t - P.eval t‖) ≤ η := hP
  have hu' : (𝔼 t, ‖(V t : ℂ) - (M:ℂ) * u t‖) ≤ ε/2 := he1
  have hscale : M * η = ε/2 := mul_div_cancel₀ _ hM.ne'
  linarith only [hu', mul_le_mul_of_nonneg_left hu hM.le, hscale]

/-- All growth and finite endpoint estimates are discharged before the
remaining mixed cube approximation theorem enters this implication. -/
theorem upper {C k r : ℕ} (h : AllStages C) (hk : 3 ≤ k) (hr : 2 ≤ r) :
    ∃ N : ℕ, 1 < N ∧ Forces r k N ∧
      log (log N) ≤ (2:ℝ)^((C+16)*k) * log (2*r)^2 :=
  UpperBudget.upper (single h) hk hr

#print axioms single
#print axioms upper
end Scales.Upper.CubeBridge
