import DTransportPaths

/-! The shared growth lemma for arbitrary starting subsets of the core,
independently of the record assignment application. -/

noncomputable section
namespace Scales.Double.Transport.Walk
open Finset Real
open scoped Classical

variable {X D T : Type} [Fintype X] [Fintype D] [Nonempty D] [Fintype T] [Nonempty T]
  {Y : Finset X} {d : D → Equiv.Perm X} {P γ : ℝ} {J : ℕ}

theorem growth {n : ℝ} (hn : 1 ≤ n) (h : Stochastic (kernel d))
    (hc : Conducts (kernel d) Y (1/(8*n))) (hy : Y.Nonempty)
    (S : T → Finset X) (hs : ∀ a, S a ⊆ Y)
    (hd : ∀ a, exp (-P)*Y.card ≤ ((S a).card:ℝ)) (hg : 0 < γ)
    (hJ : 16*n*(P+log (100*Fintype.card T/γ)) ≤ J) :
    ∃ (q : ℕ → D) (Z : Finset X), Z ⊆ Y ∧
      ((Y \ Z).card:ℝ) ≤ Y.card * (γ/100) ∧
      ∀ a, ∀ y ∈ Z, ∃ x, x 0 ∈ S a ∧ x J = y ∧ Path d Y q J x := by
  have hp : 0 < (Y.card:ℝ) := by exact_mod_cast card_pos.mpr hy
  have ha (a : T) : 0 < ((S a).card:ℝ) := lt_of_lt_of_le (by positivity) (hd a)
  have hb (a : T) : score Y (S a) ≤ exp P := by
    unfold score
    apply (sub_le_self _ zero_le_one).trans
    rw [div_le_iff₀ (ha a)]
    have hl := hd a
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hl
    exact hl
  have hn' : 0 < n := by linarith
  have hu : 1/(8*n) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨q,Z,hz,hl,hh⟩ := shared_sets S J h hc (by positivity) hu hs
    (fun a => card_pos.mp (by exact_mod_cast ha a)) hb
  exact ⟨q,Z,hz,hl.trans (mul_le_mul_of_nonneg_left (small_tail hn (pos_card T) hg hJ) hp.le),hh⟩

#print axioms growth
end Scales.Double.Transport.Walk
