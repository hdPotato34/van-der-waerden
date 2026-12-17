import DSchedulePower

/-! A task ceiling large enough for the entire schedule. -/
noncomputable section
namespace Scales.Double.Schedule
open Scales.Upper Real Finset Transport Transport.Walk Transfer
open scoped BigOperators Classical

open Delete
namespace Parameters
variable {n p k H i s b r : ℕ} {a M α : ℝ}

lemma menu_power {x : ℝ} (h : 4 ≤ x) (hax : (n:ℝ)+2 ≤ x) :
    (↑((1+(n+2)*allowance n ⌈x^20⌉₊)^n:ℕ):ℝ) ≤ x^((n+2)^5) := by
  have h0 : 0 < x := by linarith
  have h1 : 1 ≤ x := by linarith
  have hh : (⌈x^20⌉₊:ℝ) ≤ x^21 := by
    have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ x^20)).le
    rw [pow_succ x 20]
    nlinarith only [hc,h,one_le_pow₀ h1 (n:=20)]
  have hbound : (1+(n+2:ℝ)*((n+1)*⌈x^20⌉₊) : ℝ) ≤ x^24 := by
    have hn : (n:ℝ)+1 ≤ x := by linarith
    calc
      _ ≤ 1+x*(x*x^21) := by gcongr
      _ = 1+x^23 := by ring
      _ ≤ _ := by
        rw [pow_succ x 23]
        nlinarith only [h,one_le_pow₀ h1 (n:=23)]
  have he : 24*n ≤ (n+2)^5 := by
    by_cases hz : n = 0
    · subst n;decide
    have hs : 24 ≤ (n+2)^4 := le_trans (by decide : 24 ≤ 3^4)
      (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ]
    exact Nat.mul_le_mul hs (by omega)
  unfold allowance
  push_cast
  apply le_trans (pow_le_pow_left₀ (by positivity) hbound n)
  rw [← pow_mul]
  exact pow_le_pow_right₀ h1 he

theorem log_upper (h : Base n a) : log (scale 18 n a) ≤ a := by
  have hl : 0 ≤ log (scale 18 n a) := log_nonneg (h.one.trans (below 18 n h.one))
  have hu := length_upper h
  unfold length at hu
  linarith

theorem small_eta (h : Base n a) : exp (-(length n a)) ≤ 1/a := by
  have hl := h.log_one
  have hu : log a ≤ length n a := by
    have he := log_le_log h.pos (below 18 n h.one)
    rw [length]
    linarith only [he,hl]
  rw [exp_neg,one_div]
  exact (inv_le_inv₀ (exp_pos _) h.pos).mpr ((log_le_iff_le_exp h.pos).mp hu)

lemma rare_generic {x : ℝ} (h : 1 ≤ x) : x^10 * exp (-(16 * log x)) ≤ 1 := by
  have h0 : 0 < x := by linarith
  calc
    _ = exp (10 * log x + -(16 * log x)) := by
      rw [exp_add,show (10:ℝ) = ↑(10:ℕ) by norm_num,exp_nat_mul,exp_log h0]
    _ ≤ 1 := exp_le_one_iff.mpr (by linarith only [log_nonneg h])

def make (hn : 1 ≤ n) (h : Base n a) : Frame n where
  S := scale 6 n a
  A := scale 13 n a
  X := scale 18 n a
  F := scale 38 n a
  γ := 1/a
  η := exp (-(length n a))
  Δ := ⌈scale 13 n a ^ 20⌉₊
  large := h.large.trans (below _ _ h.one)
  axes := h.axes.trans (below _ _ h.one)
  room := h.room.trans (below _ _ h.one)
  cap := by
    have hh : 4+30*n ≤ (n+2)^7 := by
      have hl : 30 ≤ (n+2)^6 := le_trans (by decide : 30 ≤ 2^6)
        (Nat.pow_le_pow_left (by omega) _)
      rw [pow_succ]
      exact le_trans (by omega : 4+30*n ≤ 30*(n+2)) (Nat.mul_le_mul_right _ hl)
    exact grow 6 7 h.one hh
  tasks := grow 13 5 h.one (by
    exact le_trans (by decide : 40 ≤ 3^5) (Nat.pow_le_pow_left (by omega) _))
  budget := (log_upper h).trans (below _ _ h.one)
  width := (compose n 18 20 a).le
  positive := one_div_pos.mpr h.pos
  quarter := one_div_le_one_div_of_le (by norm_num) (by linarith only [h.large])
  reciprocal := by rw [one_div_one_div]; exact below 6 n h.one
  stable := (exp_pos _).le
  rare := rare_generic (h.one.trans (below 18 n h.one))
  extra := Nat.le_ceil _
  count := by
    rw [show (18:ℕ) = 13+5 by decide,← compose]
    exact menu_power (le_trans (by linarith only [h.large] : 4 ≤ a) (below _ _ h.one))
      (le_trans (by linarith only [h.axes] : (n:ℝ)+2 ≤ a) (below _ _ h.one))

#print axioms make
end Parameters
end Scales.Double.Schedule
