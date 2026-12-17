import LLStep

/-! A label on the full tree occurs on at most 2^t separated slots. -/
noncomputable section
namespace Scales.Convolution
open Lift Hankel

theorem multiplicity_of_detect (hdet : Hankel.Detect) (hsupp : Hankel.Support) :
    Multiplicity := by
  intro n N b B H k t T inst hk hn hb hd hN hH hB hK hT hD x J hs ha hsep hrec
  by_contra! hJ
  have hb1 : 1 ≤ b := by omega
  have hkB := base_ge hb1 hB
  have h1 : 1 < B := hk.trans hkB
  have hJ1 : 1 < J.card := lt_of_le_of_lt (Nat.succ_le_of_lt (by positivity)) hJ
  let W := treeKernel n N b B T
  let Y : List (Edge n T) → Fin k → Ambient n N → ℝ := fun p j => branch W (x j) p
  have exists_path (s : ℕ) (hst : s ≤ t) :
      ∃ p : List (Edge n T), p.length = s ∧
        ∃ q : Node J (Y p) (2^s) B H,
          (∀ i, ¬ (∀ v, (i v).val < 5^s*b) → q.z i = 0) ∧
          ∃ i, 1 ≤ |q.z i| * (B:ℝ)^(3*((b^n)^(t-s))) := by
    induction s with
    | zero =>
      have hr : ∀ j ∈ J, ∀ l ∈ J, record B H (x j) = record B H (x l) :=
        hrec [] (Nat.zero_le t)
      obtain ⟨q⟩ := node_of_affine hk hb1 hB (by omega) hJ1 ha hr
      rw [pow_zero, pow_zero, one_mul, Nat.sub_zero]
      exact ⟨[], rfl, q, fun i hi => q.support hJ1 i (fun j hj => hs j hj i hi),
        q.initial hJ1 hk hkB (by positivity) hsep⟩
    | succ s ih =>
      obtain ⟨p,hp,q,hq,hl⟩ := ih (Nat.le_of_succ_le hst)
      have hstep (a : Edge n T) :
          Y (a :: p) = fun j => child (W s a) (Y p j) := by
        funext j
        simp only [Y, branch, hp]
      have hr (a : Edge n T) : ∀ j ∈ J, ∀ l ∈ J,
          record B H (child (W s a) (Y p j)) = record B H (child (W s a) (Y p l)) := by
        have h : ∀ j ∈ J, ∀ l ∈ J,
            record B H (Y (a::p) j) = record B H (Y (a::p) l) :=
          hrec (a::p) (by simpa only [List.length_cons,hp] using hst)
        rw [hstep] at h
        exact h
      obtain ⟨a,r,hz,hr'⟩ :=
        advance hdet hsupp hk hn hb hd hN hH hB hK hT hD hst hJ q hq hl hr
      refine ⟨a::p, by simp [hp], ?_⟩
      rw [hstep]
      exact ⟨r,hz,hr'⟩
  obtain ⟨_,_,q,_,i,hi⟩ := exists_path t le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at hi
  have hw : b ≤ 5^t*b := by simpa using width_mono b (Nat.zero_le t)
  have h3 := step_precision hn hH
  exact (q.upper h1 (by omega : 3+2 ≤ H) i).not_ge hi

end Scales.Convolution
