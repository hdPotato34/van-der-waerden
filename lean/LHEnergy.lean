import LHTensor

/-! Energy estimates for the tensor of integer nodes. -/
noncomputable section
namespace Scales.Convolution.Hankel
open Finset
open scoped Classical

variable {n D B j G : ℕ}

def nodes (n D B j G : ℕ) (v : Fin n) (r : Fin D) : ℝ :=
  node D B j G v r

def energy (B j G : ℕ) (z : Grid n D → ℝ) : ℝ :=
  ∑ r, (value (nodes n D B j G) z r)^2

theorem weight_pos (hd : 2 ≤ D) (v : Fin n) : 0 < weight D j v := by
  have h : 0 < D := by omega
  unfold weight
  split <;> positivity

theorem nodes_sep (v : Fin n) (r s : Fin D) (hrs : r ≠ s) :
    1 ≤ |nodes n D B j G v r - nodes n D B j G v s| := by
  simp only [nodes, node, Nat.cast_add, add_sub_add_left_eq_sub]
  rcases lt_or_gt_of_ne hrs with h|h
  · refine le_trans ?_ (neg_le_abs _)
    rw [neg_sub, le_sub_iff_add_le']
    exact_mod_cast (show r.val + 1 ≤ s.val from h)
  · refine le_trans ?_ (le_abs_self _)
    rw [le_sub_iff_add_le']
    exact_mod_cast (show s.val + 1 ≤ r.val from h)

theorem nodes_inj (v : Fin n) : Function.Injective (nodes n D B j G v) := by
  intro r s he
  by_contra h
  have hh := nodes_sep (B := B) (j := j) (G := G) v r s h
  rw [he, sub_self, abs_zero] at hh
  exact (not_lt_of_ge hh) zero_lt_one

theorem nodes_bound (hd : 2 ≤ D) (hB : D+2 ≤ B) (hj : 1 ≤ j) (hG : 0 < G)
    (v : Fin n) (r : Fin D) :
    1 + |nodes n D B j G v r| ≤ ((B:ℝ)^(2*G*D^(j-1))) := by
  have hbe : 1 ≤ B := by omega
  have hw : weight D j v ≤ D^(j-1) := by
    unfold weight
    split
    · exact Nat.pow_le_pow_right (by omega) (by omega)
    · exact Nat.one_le_pow _ _ (by omega)
  let q := B^(G*D^(j-1))
  have hq : B ≤ q := Nat.le_self_pow (by have := weight_pos (j := j) hd v
                                         have : 0 < D := by omega
                                         positivity) B
  have h0 : 0 ≤ nodes n D B j G v r := Nat.cast_nonneg _
  rw [abs_of_nonneg h0, show 2*G*D^(j-1) = G*D^(j-1)*2 by ring, pow_mul]
  change 1 + (↑(node D B j G v r) : ℝ) ≤ _
  have he : 1 + node D B j G v r ≤ q^2 := by
    have h1 : B^(G*weight D j v) ≤ q :=
      Nat.pow_le_pow_right hbe (Nat.mul_le_mul_left G hw)
    have h2 : 2*q ≤ q^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    unfold node
    omega
  exact_mod_cast he

theorem energy_bounds (hd : 2 ≤ D) (hB : D+2 ≤ B) (hj : 1 ≤ j) (hG : 0 < G)
    (hc : D^n ≤ B) (z : Grid n D → ℝ) (k : Grid n D)
    (hk : ∀ i, |z i| ≤ |z k|) (hn : 0 < n) :
    let M := |z k|
    let E := n*G*D^j
    M^2 ≤ (B:ℝ)^(15*E) * energy B j G z ∧
    energy B j G z ≤ (B:ℝ)^(15*E) * M^2 := by
  let E := n*G*D^j
  have he : 1 ≤ E := by
    have : 0 < D := by omega
    exact Nat.succ_le_of_lt (by unfold E; positivity)
  have hb : 1 ≤ (B:ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
  let X := (B:ℝ)^(2*G*D^(j-1))
  let W := (B:ℝ)^(2*E)
  have hw : (∏ _ : Fin n, X^D) ≤ W := by
    rw [prod_const, card_univ, Fintype.card_fin]
    unfold X W E
    rw [← pow_mul, ← pow_mul]
    have hD : D^j = D^(j-1)*D := by rw [← pow_succ, Nat.sub_add_cancel hj]
    rw [hD]
    exact le_of_eq (by congr 1; ring)
  obtain ⟨lo,up⟩ := tensor_bounds (nodes n D B j G)
    (fun v => lw_inverse _ (nodes_inj v)) nodes_sep
    (fun _ => X) (fun _ => one_le_pow₀ hb) (nodes_bound hd hB hj hG) W |z k| hw z hk k
  let C := ((D^n : ℕ) : ℝ)
  have hC : C ≤ (B:ℝ)^E := (show C ≤ B by unfold C; exact_mod_cast hc).trans (le_self_pow₀ hb (by omega))
  have hC0 : 0 ≤ C := by unfold C; positivity
  have hCW : (C*W)^2 ≤ (B:ℝ)^(6*E) := by
    have he' : C*W ≤ (B:ℝ)^(3*E) := by
      refine (mul_le_mul_of_nonneg_right hC (by unfold W; positivity)).trans ?_
      unfold W
      rw [← pow_add, show E+2*E=3*E by omega]
    rw [show 6*E=3*E*2 by omega, pow_mul]
    exact pow_le_pow_left₀ (by unfold W; positivity) he' _
  dsimp only
  constructor
  · rw [sq_abs]
    refine lo.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    exact hCW.trans (pow_le_pow_right₀ hb (show 6*E ≤ 15*E by omega))
  · refine up.trans ?_
    rw [mul_pow, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine (mul_le_mul hC hCW (sq_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hb (show E+6*E ≤ 15*E by omega)

end Scales.Convolution.Hankel
