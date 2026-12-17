import DOrderPad

/-! A root-weight inequality on ordinary progressions survives
restriction to a cyclic chain. At most one wrap doubles the allowance. -/
noncomputable section
namespace Scales.Double.Order
open Scales.Upper Scales.Upper.CubeDefs Real Finset
open scoped BigOperators Classical

variable {p q W : ℕ}
local notation "F" => ZMod p

def Capped (w : F → ℝ) (L : ℝ) : Prop :=
  ∀ a d m : ℕ, 0 < d → (∀ j < m, a + j*d < p) →
    ∑ j ∈ range m, w ↑(a+j*d) ≤ L

lemma Capped.nonneg {w : F → ℝ} {L : ℝ} (h : Capped w L) : 0 ≤ L := by
  simpa using h 0 1 0 (by norm_num) (by simp)

lemma split_initial {a d N : ℕ} (m : ℕ) :
    ∃ c ≤ m, ∀ j < m, j < c ↔ a + j*d < N := by
  induction m with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ m ih =>
    obtain ⟨c,hc,hh⟩ := ih
    by_cases e : a + m*d < N
    · refine ⟨m+1,le_rfl,fun j hj => iff_of_true hj ?_⟩
      exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hj)) _) e
    · refine ⟨c,Nat.le_succ_of_le hc,fun j hj => ?_⟩
      by_cases h : j = m
      · subst j
        omega
      · exact hh _ (by omega)

lemma sum_initial {f : ℕ → ℝ} {c m : ℕ} (hc : c ≤ m)
    (hf : ∀ j < m, c ≤ j → f j = 0) :
    ∑ j ∈ range m, f j = ∑ j ∈ range c, f j := by
  symm
  apply sum_subset (range_mono hc)
  intro j hj hk
  simp only [mem_range] at hj hk
  exact hf j hj (le_of_not_gt hk)

lemma Capped.wrap {w : F → ℝ} {L : ℝ} (h : Capped w L)
    (a d m : ℕ) (hd : 0 < d) (hb : ∀ j < m, a + j*d < 2*p) :
    ∑ j ∈ range m, w ↑(a+j*d) ≤ 2*L := by
  obtain ⟨c,hc,hc'⟩ := split_initial (a:=a) (d:=d) (N:=p) m
  rw [← Nat.add_sub_of_le hc, sum_range_add, two_mul]
  apply add_le_add
  · exact h a d c hd (fun j hj => (hc' j (hj.trans_le hc)).mp hj)
  · by_cases e : c = m
    · simp [e,h.nonneg]
    have h0 : p ≤ a+c*d := by
      have := hc' c (by omega)
      omega
    let b := a+c*d-p
    have he (j : ℕ) : a + (c+j)*d = (b + j*d) + p := by
      dsimp [b]
      rw [add_mul]
      omega
    convert h b d (m-c) hd (fun j hj => by
      have := hb (c+j) (by omega)
      rw [he] at this
      omega) using 1
    apply sum_congr rfl
    intro j _
    simp [he]

lemma Capped.sub [NeZero p] [NeZero q] {w : F → ℝ} {L : ℝ} (h : Capped w L)
    (z : F) {v : ℕ} (hv : 0 < v) (hvp : v*W ≤ p) :
    Capped (subroot w z v W q) (2*L) := by
  intro a d m hd hb
  obtain ⟨c,hc,hc'⟩ := split_initial (a:=a) (d:=d) (N:=W) m
  rw [sum_initial hc (fun j hj hj' => by
    simp only [subroot,ZMod.val_natCast_of_lt (hb j hj)]
    exact ite_eq_right (mt (hc' j hj).mpr (not_lt.mpr hj')))]
  have he (j : ℕ) : z.val + v*a + j*(v*d) = z.val + v*(a+j*d) := by ring
  have hb' (j : ℕ) (hj : j < c) : z.val + v*a + j*(v*d) < 2*p := by
    have h1 := Nat.mul_lt_mul_of_pos_left ((hc' j (hj.trans_le hc)).mp hj) hv
    rw [he]
    have := z.val_lt
    omega
  refine le_trans (le_of_eq ?_) (h.wrap _ _ _ (Nat.mul_pos hv hd) hb')
  apply sum_congr rfl
  intro j hj
  have hk := mem_range.mp hj
  simp only [subroot, ZMod.val_natCast_of_lt (hb j (hk.trans_le hc)),
    ite_eq_left ((hc' j (hk.trans_le hc)).mp hk), he]
  simp only [Nat.cast_add,Nat.cast_mul,
    ZMod.natCast_zmod_val]
#print axioms Capped.sub

lemma Capped.total [NeZero p] {w : F → ℝ} {L : ℝ} (h : Capped w L) :
    𝔼 x, w x ≤ L / p := by
  rw [Fintype.expect_eq_sum_div_card, ZMod.card,
    root_sum w (le_refl p) (fun x hx => (hx x.val_lt).elim)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Fin.sum_univ_eq_sum_range (fun j => w j)]
  simpa using h 0 1 p (by simp) (by simp)

lemma score_zero [NeZero p] {w : F → ℝ} {L : ℝ} (h : Capped w L)
    {A : Type} (P : Table p 0 A) : P.score w ≤ L / p := by
  apply expect_le univ_nonempty
  intro t _
  have hE (x : F) : P.eval x t = P.eval 0 t := by
    unfold Table.eval
    congr 1
    funext ω
    rw [Subsingleton.elim ω (origin 0), P.phi0 (_ + _), P.phi0 (_ + _)]
  simp_rw [hE,← expect_mul]
  have h0 : 0 ≤ L := h.nonneg
  exact (mul_le_mul_of_nonneg_right h.total (P.eval_bounds 0 t).1).trans
    (mul_le_of_le_one_right (by positivity) (P.eval_bounds 0 t).2)

#print axioms score_zero

end Scales.Double.Order
