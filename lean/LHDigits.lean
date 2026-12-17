import LHEnergy

/-! All the base-D choices and a uniform bound for rounding the nodes. -/
noncomputable section
namespace Scales.Convolution.Hankel
open Finset
open scoped Classical

variable {n D B j G : ℕ}

theorem digits (hd : 2 ≤ D) (hj : j ≤ n) (q : ℕ) (hq : q < D^j) :
    ∃ p : Grid n D, (∑ v, weight D j v * (p v).val) = q ∧
      ∀ v, j ≤ v.val → (p v).val = 0 := by
  induction j generalizing q with
  | zero =>
    have : q = 0 := by simpa using hq
    refine ⟨fun _ => ⟨0,by omega⟩,?_⟩
    simp [this]
  | succ j ih =>
    have hpow : 0 < D^j := pow_pos (by omega) _
    have hdiv : q / D^j < D := by
      rw [Nat.div_lt_iff_lt_mul hpow, mul_comm, ← pow_succ]
      exact hq
    obtain ⟨p,hp,hz⟩ := ih (by omega) _ (Nat.mod_lt q hpow)
    let a : Fin n := ⟨j,hj⟩
    let r : Grid n D := fun v => if v = a then ⟨q/D^j,hdiv⟩ else p v
    refine ⟨r,?_,?_⟩
    · have he (v : Fin n) :
          weight D (j+1) v * (r v).val =
          weight D j v * (p v).val + if v = a then D^j*(q/D^j) else 0 := by
        by_cases hv : v = a
        · subst v
          simp [r, weight, hz a (show j ≤ a.val by exact le_rfl), a]
        · have hv' : v.val ≠ j := fun h => hv (Fin.ext h)
          have he' : v.val < j + 1 ↔ v.val < j := by omega
          simp [r, weight, hv, he']
      simp only [he, sum_add_distrib, hp]
      simpa using Nat.mod_add_div q (D^j)
    · intro v hv
      have hv' : v ≠ a := by
        intro h
        subst v
        change j + 1 ≤ j at hv
        omega
      simp [r, hv', hz v (by omega)]

private theorem correction_pow (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    (1+x)^m * (1 - (m:ℝ)*x) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, Nat.cast_succ]
    have he : (1+x) * (1 - ((m:ℝ)+1)*x) ≤ 1 - (m:ℝ)*x := by
      nlinarith [show 0 ≤ ((m:ℝ)+1)*x^2 by positivity]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans ih

theorem correction_bound (hb : 2*n*D*D ≤ B) (hB : 0 < B) :
    (1 + (D:ℝ)/B)^(n*D) ≤ 2 := by
  have h : (↑(n*D:ℕ):ℝ) * ((D:ℝ)/B) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    simp only [Nat.cast_mul]
    rw [show (n:ℝ)*D*D*2=2*n*D*D by ring]
    exact_mod_cast hb
  have he := correction_pow ((D:ℝ)/B) (by positivity) (n*D)
  have h' := (mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ 1 - (↑(n*D:ℕ):ℝ) * ((D:ℝ)/B) by linarith)
    (show 0 ≤ (1 + (D:ℝ)/B)^(n*D) by positivity)).trans he
  linarith

theorem mon_bounds (hd : 2 ≤ D) (hB : D+2 ≤ B) (hb : 2*n*D*D ≤ B)
    (hG : 0 < G) (p ρ : Grid n D) (q : ℕ)
    (hq : ∑ v, weight D j v * (p v).val = q) :
    (B:ℝ)^(G*q) ≤ mon (nodes n D B j G) ρ p ∧
    mon (nodes n D B j G) ρ p ≤ (B:ℝ)^(G*q) * 2 := by
  have hb0 : 0 < B := by omega
  have hb1 : 1 ≤ (B:ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
  let a := fun v : Fin n => (B:ℝ)^(G*weight D j v)
  let e := 1 + (D:ℝ)/B
  have hnode (v : Fin n) : nodes n D B j G v (ρ v) = a v + (ρ v).val := by
    simp [nodes, node, a]
  have ha (v : Fin n) : 0 ≤ a v := by unfold a; positivity
  have he : 1 ≤ e := le_add_of_nonneg_right (by positivity)
  have hu (v : Fin n) : nodes n D B j G v (ρ v) ≤ a v * e := by
    have hav : (B:ℝ) ≤ a v := le_self_pow₀ hb1 (by
      have := weight_pos (j := j) hd v
      positivity)
    rw [hnode]
    unfold e
    rw [mul_add, mul_one]
    apply add_le_add_right
    have ht := mul_le_mul_of_nonneg_right hav (show (0:ℝ) ≤ D/(B:ℝ) by positivity)
    rw [mul_div_cancel₀ _ (by positivity : (B:ℝ) ≠ 0)] at ht
    exact le_trans (by exact_mod_cast (ρ v).isLt.le) ht
  have heq : ∏ v, (a v)^(p v).val = (B:ℝ)^(G*q) := by
    unfold a
    simp only [← pow_mul, prod_pow_eq_pow_sum, mul_assoc]
    rw [← mul_sum, hq]
  constructor
  · rw [← heq]
    unfold mon
    exact prod_le_prod₀ (fun v _ => pow_nonneg (ha v) _)
      (fun v _ => pow_le_pow_left₀ (ha v) (by rw [hnode]; exact le_add_of_nonneg_right (by positivity)) _)
  · calc
      _ ≤ ∏ v, ((a v)^(p v).val * e^D) := by
        refine prod_le_prod₀ (fun v _ => pow_nonneg (Nat.cast_nonneg _) _) ?_
        intro v _
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (hu v) _).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he (p v).isLt.le)
          (pow_nonneg (ha v) _)
      _ ≤ (B:ℝ)^(G*q) * 2 := by
        rw [prod_mul_distrib, heq, prod_const, card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm D n]
        exact mul_le_mul_of_nonneg_left (correction_bound hb hb0) (by positivity)

end Scales.Convolution.Hankel
