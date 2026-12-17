import DGuardShift

/-! A direct Pexider argument. Two accurate sections at a prescribed
separation witness a common increment, without choosing any modal fibres. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper LocalAffine CommonIncrements TargetBohr Finset
open scoped Classical BigOperators

variable {G X Y : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
  {T F : X → G} {U H : Y → G} {Φ : G → G} {d : G}

def Fit (T F : X → G) (U H : Y → G) (Φ : G → G) (y : Y) (x : X) :=
  test (F x + H y = Φ (T x + U y))

def Accurate (μ : X → ℝ) (T F : X → G) (U H : Y → G) (Φ : G → G) (y : Y) :=
  1 - 1/4096 ≤ avg μ (Fit T F U H Φ y)

omit [DecidableEq G] [Fintype G] in
theorem accurate_mass (hμ : Law μ) (hν : Law ν)
    (h : 1 - 1/2^80 ≤ avg ν (fun y => avg μ (Fit T F U H Φ y))) :
    3/4 ≤ avg ν (fun y => test (Accurate μ T F U H Φ y)) := by
  have hh : avg ν (fun y => avg μ (Fit T F U H Φ y)) ≤
      (1-1/4096) + avg ν (fun y => test (Accurate μ T F U H Φ y))/4096 := by
    conv_rhs => lhs; rw [← one_mul (1-1/4096:ℝ)]; lhs; rw [← hν.unit]
    unfold avg
    rw [sum_mul,div_eq_mul_inv (∑ y, _),sum_mul,← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [mul_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hν.nn _)
    change avg μ (Fit T F U H Φ y) ≤ 1 - 1/4096 + test (Accurate μ T F U H Φ y) * 4096⁻¹
    by_cases hy : Accurate μ T F U H Φ y
    · have ht := (average_bounds hμ.nn hμ.unit.le (Fit T F U H Φ y) (fun _ => test_bounds _)).2
      rw [show test (Accurate μ T F U H Φ y) = 1 by simp [test,hy]]
      linarith
    · rw [show test (Accurate μ T F U H Φ y) = 0 by simp [test,hy],zero_mul,add_zero]
      exact (not_le.mp hy).le
  linarith

theorem find_increment (hμ : Law μ) (hν : Law ν)
    (h : 1 - 1/2^80 ≤ avg ν (fun y => avg μ (Fit T F U H Φ y)))
    (ht : Smooth T μ d) (hu : Smooth U ν d) :
    ∃ c : G, avg μ (fun x =>
      1 - score (kernel T μ hμ.nn) F (T x+d) (F x+c)) ≤ 1/1024 := by
  obtain ⟨y,z,hy,hz,he⟩ := two_hits hν hu (accurate_mass hμ hν h)
  let P := kernel T μ hμ.nn
  let f := Fit T F U H Φ
  refine ⟨H z-H y,?_⟩
  have hm := (abs_le.mp (shift_average hμ ht (f y) fun _ => test_bounds _)).1
  have hs (x : X) : f z x + move P d (f y) x ≤
      1 + score P F (T x+d) (F x+(H z-H y)) := by
    by_cases hx : F x + H z = Φ (T x + U z)
    · rw [show f z x = 1 by simp [f,Fit,test,hx]]
      apply add_le_add_right
      refine sum_le_sum fun w _ => ?_
      by_cases hw : P.K (T x+d) w = 0
      · simp [hw]
      have htw := P.supp _ _ hw
      have hiff : F w + H y = Φ (T w + U y) ↔ F w = F x+(H z-H y) := by
        rw [htw,show T x+d+U y = T x+U z by rw [he]; abel,← hx,
          eq_sub_iff_add_eq.symm,add_sub_assoc]
      simp [f,Fit,test,hiff,mul_ite]
    · rw [show f z x = 0 by simp [f,Fit,test,hx],zero_add]
      exact (average_bounds (P.nn _) (P.unit _) (f y) (fun _ => test_bounds _)).2.trans
        (le_add_of_nonneg_right (score_bounds _ _ _ _).1)
  have hh := sum_le_sum (s := univ) (fun x _ => mul_le_mul_of_nonneg_left (hs x) (hμ.nn x))
  simp only [mul_add,mul_one,sum_add_distrib,hμ.unit] at hh
  change 1 - 1/4096 ≤ avg μ (f y) at hy
  change 1 - 1/4096 ≤ avg μ (f z) at hz
  change -(1/65536) ≤ avg μ (move P d (f y)) - avg μ (f y) at hm
  change avg μ (fun x => 1 - score P F (T x+d) (F x+(H z-H y))) ≤ _
  unfold avg at *
  simp only [mul_sub,mul_one,sum_sub_distrib,hμ.unit]
  linarith

theorem pexider (hμ : Law μ) (hν : Law ν)
    (h : 1 - 1/2^80 ≤ avg ν (fun y => avg μ (Fit T F U H Φ y)))
    {B C : Finset G} (ho : Overlap B C)
    (ht : ∀ d ∈ B, Smooth T μ d) (hu : ∀ d ∈ B, Smooth U ν d) :
    ∃ (W : Finset X) (φ : G → G), 1/2 ≤ ∑ x ∈ W, μ x ∧
      AdditiveOn C φ ∧ Agrees W T F C φ := by
  let P := kernel T μ hμ.nn
  have hm : ∀ d, ∃ c : G, d ∈ B →
      avg μ (fun x => 1 - score P F (T x+d) (F x+c)) ≤ 1/1024 := by
    intro d
    by_cases hd : d ∈ B
    · obtain ⟨c,hc⟩ := find_increment hμ hν h (ht d hd) (hu d hd)
      exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun hh => (hd hh).elim⟩
  choose ψ hψ using hm
  have hs : Stable P ψ F μ B := by
    refine ⟨hμ,hψ,?_⟩
    intro d hd v hv
    have hh := (abs_le.mp (shift_average hμ (ht d hd) v hv)).2
    change avg μ (move P d v) - avg μ v ≤ 1/65536 at hh
    linarith
  obtain ⟨W,hw,hw'⟩ := hs.many ho.1 Subset.rfl (by simp)
  obtain ⟨φ,ha,hg⟩ := differences P F ho ⟨Subset.rfl,by simp⟩ hs.freiman hw'
  exact ⟨W,φ,hw,ha,hg⟩

#print axioms pexider

end Scales.Double.Guard
