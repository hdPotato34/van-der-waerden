import PackingInduction
import WeylDetect

/-! Simultaneous small fractional parts for pure monomials. The proof
uses finite integer packings in place of geometry of numbers. -/
noncomputable section
namespace Scales.Upper.Return

def cap (t k X : ℕ) := (4 * X^(8*t^2))^(2^(4*k))

variable {k t R X : ℕ}

theorem detects (hk : 1 ≤ k) (ht : 1 ≤ t) (hR : 8 ≤ R) (hx : X = 8*t*R) :
    Detects k t R (X^4) (cap t k X) := by
  subst X
  intro β M hM hh
  let X := 8*t*R
  let δ := 1 / (X:ℝ)^(8*t^2)
  have hX : 8 ≤ X := by unfold X; nlinarith
  have hx' : (8:ℝ) ≤ X := by exact_mod_cast hX
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    ((by linarith : (2:ℝ) ≤ X).trans (le_self_pow₀ (by linarith) (by positivity)))
  have hcap : (4/δ)^(2^(4*k)) = (cap t k X:ℝ) := by
    unfold δ cap
    push_cast
    rw [div_eq_mul_inv, one_div, inv_inv]
  have hp : 1 ≤ cap t k X := Nat.one_le_iff_ne_zero.mpr (by unfold cap; positivity)
  obtain ⟨a,ha,hs,hsep⟩ := Weyl.detect ht hk (hp.trans hM) hR β hh
  obtain ⟨l,hl,hl',b,hb⟩ := Weyl.scalar_weyl (M:=M) (θ:=dot a β) hk hd hd'
    (hcap.le.trans (by exact_mod_cast hM)) hs
  rw [hcap] at hl' hb
  exact ⟨a,ha,hsep,l,hl,by exact_mod_cast hl',b,hb⟩

private theorem pack_size (ht : 1 ≤ t) (hX : 8*t ≤ X) (k : ℕ) :
    size t (X^4) (cap t k X) ≤ X^((7 + 11*t + (1+8*t^2)*2^(4*k))*(2*t)) := by
  have hx : 1 ≤ X := by omega
  let Q := 8*t*X^4
  have hQ : Q ≤ X^5 :=
    (Nat.mul_le_mul_right _ hX).trans (by exact le_of_eq (pow_succ' X 4).symm)
  have hJ : (4*t*(2*t*(Q*X^4)))^t ≤ X^(11*t) := by
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    calc
      4*t*(2*t*(Q*X^4)) ≤ X*(X*(X^5*X^4)) := Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hQ))
      _ = X^11 := by ring
  have hH : cap t k X ≤ X^((1+8*t^2)*2^(4*k)) := by
    rw [pow_mul, pow_add, pow_one]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega : 4 ≤ X)) _
  rw [pow_mul, pow_add, pow_add]
  apply Nat.pow_le_pow_left
  have h64 : 64 ≤ X^2 := (by decide : 64 ≤ 8^2).trans (Nat.pow_le_pow_left (by omega) 2)
  unfold budget
  rw [show X^7 * X^(11*t) * X^((1+8*t^2)*2^(4*k)) =
    X^2 * X^(11*t) * (X^5 * X^((1+8*t^2)*2^(4*k))) by ring]
  apply le_trans _ (Nat.mul_le_mul (Nat.mul_le_mul h64 hJ) (Nat.mul_le_mul hQ hH))
  apply le_of_eq
  change 32 * (4*t*(2*t*(Q*X^4)))^t * (2*Q*cap t k X) = _
  ring

def exponent (t k : ℕ) := 2^(4*k+8)*t^4

private theorem exp_bound (ht : 1 ≤ t) (k : ℕ) :
    3*t*((7 + 11*t + (1+8*t^2)*2^(4*k))*(2*t)) ≤ exponent t k := by
  have htt : t ≤ t^2 := Nat.le_self_pow (by decide) t
  have htp : 1 ≤ 2^(4*k) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h1 : 7 + 11*t ≤ 18*t^2*2^(4*k) :=
    (by omega : 7 + 11*t ≤ 18*t^2).trans (Nat.le_mul_of_pos_right _ htp)
  unfold exponent
  rw [pow_add]
  calc
    _ ≤ 3*t*((18*t^2*2^(4*k) + (9*t^2)*2^(4*k))*(2*t)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.add_le_add h1 (Nat.mul_le_mul_right _ (by omega))))
    _ = 162 * (2^(4*k) * t^4) := by ring
    _ ≤ 2^(4*k) * 2^8 * t^4 := by
      rw [mul_comm (2^(4*k)) (2^8), mul_assoc (2^8)]
      exact Nat.mul_le_mul_right _ (by decide : 162 ≤ 2^8)

theorem monomial (hk : 1 ≤ k) (ht : 1 ≤ t) (hR : 8 ≤ R) (β : Fin t → ℝ) :
    hit k (R ^ exponent t k) R β := by
  let X := 8*t*R
  have hX : 8*t ≤ X := Nat.le_mul_of_pos_right _ (by omega)
  have hx : 0 < X := by omega
  have hx' : X ≤ R^(3*t) := by
    have ht' : t ≤ R^t := (Nat.lt_two_pow_self (n:=t)).le.trans (Nat.pow_le_pow_left (by omega) _)
    have hr : R ≤ R^t := Nat.le_self_pow (by omega) _
    rw [show 3*t = t+t+t by omega, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hR.trans hr) ht') hr
  have hb := (pack_size ht hX k).trans (Nat.pow_le_pow_left hx' _)
  rw [← pow_mul] at hb
  have hh := hb.trans (Nat.pow_le_pow_right (by omega) (exp_bound ht k))
  obtain ⟨n,hn,hn',hhit⟩ := hit_of_detects hk ht
    (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
    (by exact Nat.one_le_iff_ne_zero.mpr (by unfold cap; positivity))
    (detects hk ht hR (rfl : X = 8*t*R)) β
  exact ⟨n,hn,hn'.trans hh,hhit⟩

#print axioms monomial
end Scales.Upper.Return
