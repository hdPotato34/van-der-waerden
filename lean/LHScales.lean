import LHEnergy

/-! Choosing the number of active axes and the power of two.
All comparisons are between integer powers, without logarithms. -/
noncomputable section
namespace Scales.Convolution.Hankel
open Finset
open scoped Classical

variable {n D B r T j G : ℕ}

theorem choose_axes (hn : 0 < n) (hd : 2 ≤ D) (hb : 1 < (B:ℝ))
    (hT : r ≤ 2^T) (hD : D ≤ 2^T) {M : ℝ}
    (hu : M * (B:ℝ)^(100*n*D) ≤ 1)
    (hl : 1 ≤ M * (B:ℝ)^(3*r*D^n)) :
    ∃ j ∈ Icc 1 n, ∃ g ≤ T, (2^g ≤ D ∨ 2^g ≤ r) ∧
      M * (B:ℝ)^(50*(n*2^g*D^j)) ≤ 1 ∧
      1 ≤ M * (B:ℝ)^(100*(n*2^g*D^j)) := by
  have hM : 0 < M := pos_of_mul_pos_left (zero_lt_one.trans_le hl) (by positivity)
  have mono {i k : ℕ} (h : i ≤ k) :
      M * (B:ℝ)^i ≤ M * (B:ℝ)^k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le h) hM.le
  let P := fun j => M * (B:ℝ)^(50*(n*D^j)) ≤ 1
  have h1 : P 1 := by
    unfold P
    rw [pow_one]
    exact (mono (by rw [Nat.mul_assoc 100 n D]; omega)).trans hu
  let j := Nat.findGreatest P n
  have hj1 : 1 ≤ j := Nat.le_findGreatest hn h1
  have hjn : j ≤ n := Nat.findGreatest_le _
  have hj : P j := Nat.findGreatest_spec hn h1
  let Q := fun g : ℕ => M * (B:ℝ)^(50*(n*2^g*D^j)) ≤ 1
  have h0 : Q 0 := by simpa [Q] using hj
  let g := Nat.findGreatest Q T
  have hgT : g ≤ T := Nat.findGreatest_le _
  have hg : Q g := Nat.findGreatest_spec (Nat.zero_le T) h0
  have hgt : 50 * (n * 2^g * D^j) ≤ 3*r*D^n := by
    by_contra! hh
    have e := mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hb hh) hM
    exact (not_lt_of_ge hg) (hl.trans_lt e)
  have hsize : 2^g ≤ D ∨ 2^g ≤ r := by
    by_cases h : j = n
    · right
      rw [h] at hgt
      have he : 50 * (n * 2^g) ≤ 3*r := by
        rw [← Nat.mul_assoc] at hgt
        exact Nat.le_of_mul_le_mul_right hgt (pow_pos (by omega) _)
      have := Nat.le_mul_of_pos_left (2^g) hn
      omega
    · left
      by_contra! hb'
      have : ¬ P (j+1) := (Nat.findGreatest_eq_iff (P:=P) (k:=n) (m:=j)).mp
        rfl |>.2.2 (Nat.lt_succ_self _) (by omega)
      apply this
      unfold P
      apply le_trans _ hg
      apply mono
      rw [pow_succ, Nat.mul_comm (D^j) D, ← Nat.mul_assoc n D (D^j)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb'.le))
  refine ⟨j, mem_Icc.mpr ⟨hj1,hjn⟩,g,hgT,hsize,hg,?_⟩
  by_cases h : g = T
  · have h2 : r ≤ 2^g := by rwa [h]
    by_cases hj' : j = n
    · refine hl.trans (mono ?_)
      rw [hj', ← Nat.mul_assoc]
      have h3 := Nat.le_mul_of_pos_left (2^g) hn
      exact Nat.mul_le_mul_right _ (by omega)
    · have hp : ¬ P (j+1) := (Nat.findGreatest_eq_iff (P:=P) (k:=n) (m:=j)).mp
        rfl |>.2.2 (Nat.lt_succ_self _) (by omega)
      unfold P at hp
      refine (lt_of_not_ge hp).le.trans (mono ?_)
      rw [pow_succ, Nat.mul_comm (D^j) D, ← Nat.mul_assoc n D (D^j), h]
      exact Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD))
  · have hq : ¬ Q (g+1) := (Nat.findGreatest_eq_iff (P:=Q) (k:=T) (m:=g)).mp
      rfl |>.2.2 (Nat.lt_succ_self _) (by omega)
    unfold Q at hq
    rw [pow_succ, show 50*(n*(2^g*2)*D^j)=100*(n*2^g*D^j) by ring] at hq
    exact (lt_of_not_ge hq).le

theorem crossing {S M : ℝ} (hb : 1 < (B:ℝ)) (hn : 0 < n)
    (hd : 2 ≤ D) (hG : 0 < G)
    (hm : 0 ≤ M) (hs : 0 ≤ S)
    (hu : M * (B:ℝ)^(50*(n*G*D^j)) ≤ 1)
    (hl : 1 ≤ M * (B:ℝ)^(100*(n*G*D^j)))
    (lo : M^2 ≤ (B:ℝ)^(15*(n*G*D^j)) * S)
    (up : S ≤ (B:ℝ)^(15*(n*G*D^j)) * M^2) :
    ∃ a ≤ 300*n*D^j, 1 ≤ S * (B:ℝ)^(G*a) * (B:ℝ)^(3*G) ∧
      S * (B:ℝ)^(G*a) * (B:ℝ)^2 ≤ 1 := by
  let E := n*G*D^j
  have hle : G ≤ E := by
    have hh := Nat.le_mul_of_pos_left G hn
    exact hh.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  have hfirst : S * (B:ℝ)^2 ≤ 1 := by
    calc
      _ ≤ ((B:ℝ)^(15*E) * M^2) * (B:ℝ)^2 := by
        exact mul_le_mul_of_nonneg_right up (by positivity)
      _ = M^2 * (B:ℝ)^(15*E+2) := by rw [pow_add]; ring
      _ ≤ M^2 * (B:ℝ)^(50*E*2) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hb.le (by omega)) (sq_nonneg _)
      _ = (M * (B:ℝ)^(50*E))^2 := by rw [pow_mul, mul_pow]
      _ ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hu 2
  let P := fun a : ℕ => 1 ≤ S * (B:ℝ)^(G*a) * (B:ℝ)^(3*G)
  have hlast : P (300*n*D^j) := by
    unfold P
    calc
      1 ≤ (M * (B:ℝ)^(100*E))^2 := one_le_pow₀ hl
      _ = M^2 * (B:ℝ)^(100*E*2) := by rw [mul_pow, ← pow_mul]
      _ ≤ ((B:ℝ)^(15*E)*S) * (B:ℝ)^(100*E*2) :=
        mul_le_mul_of_nonneg_right lo (by positivity)
      _ = S * (B:ℝ)^(15*E + 100*E*2) := by rw [pow_add]; ring
      _ ≤ S * (B:ℝ)^(G*(300*n*D^j)+3*G) := by
        apply mul_le_mul_of_nonneg_left _ hs
        apply pow_le_pow_right₀ hb.le
        rw [show G*(300*n*D^j) = 300*E by unfold E; ring]
        omega
      _ = _ := by rw [pow_add, mul_assoc S]
  have hp : ∃ a, P a := ⟨_,hlast⟩
  refine ⟨Nat.find hp, Nat.find_min' hp hlast, Nat.find_spec hp, ?_⟩
  cases h : Nat.find hp with
  | zero => simpa using hfirst
  | succ a =>
    have ha : ¬ P a := Nat.find_min hp (show a < Nat.find hp by omega)
    unfold P at ha
    refine le_trans ?_ (lt_of_not_ge ha).le
    rw [mul_assoc, ← pow_add, mul_assoc S, ← pow_add]
    apply mul_le_mul_of_nonneg_left _ hs
    apply pow_le_pow_right₀ hb.le
    rw [Nat.mul_succ]
    omega

end Scales.Convolution.Hankel
