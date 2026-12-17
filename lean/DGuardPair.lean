import DGuardModal
import DGuardCount

/-! Pair the eight right abscissae, conditioning on the four extra left
points and three free displacements. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper TargetBohr Finset
open scoped Classical BigOperators

abbrev Shifts (p : ℕ) := ZMod p × ZMod p × ZMod p
abbrev Data (p : ℕ) := Four p × Shifts p
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

def last (z : Data p) := sx z.1 - z.2.1 - z.2.2.1 - z.2.2.2

def firstPair (A X : Row p) (z : Data p) :=
  both (tilt A X z.2.1) (tilt X X z.2.2.1)

def secondPair (X : Row p) (z : Data p) :=
  both (tilt X X z.2.2.2) (tilt X X (last z))

def base (X : Row p) (z : Data p) := quad X X z.1 / (p:ℝ)^3

def fourDensity (X : Row p) (s : F) (u : Shifts p) :=
  let f := fun a => square (col X) a / p
  f u.1 * f u.2.1 * (f u.2.2 * f (s-u.1-u.2.1-u.2.2))

theorem proj_oct (X : Row p) (s : F) :
    proj tx (oct X X) s = ∑ u, fourDensity X s u := by
  have hq (z : F) : proj sx (quad X X) z =
      ∑ t, square (col X) t / p * (square (col X) (z-t) / p) := by
    unfold sx quad
    rw [proj_add absc (both X X) (both X X)]
    simp only [proj_both,square]
  unfold tx oct
  rw [proj_add sx (quad X X) (quad X X)]
  simp only [hq]
  conv_lhs => enter [2, a]; rw [sum_mul]; enter [2,b]; rw [mul_sum]
  rw [sum_comm]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  symm
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun b => ?_
  refine sum_congr rfl fun c _ => ?_
  rw [show Equiv.addLeft a b = a+b by rfl]
  simp only [fourDensity,add_sub_cancel_left,sub_add_eq_sub_sub]

private theorem regroup (P a b c d e f g h w : ℝ) (hp : 0 < P) :
    P * (a*b*(c*d)*w) * (e/P*(f/P)*(g/P*(h/P))) =
      w/P^3 * (a*e*(b*f)*(c*g*(d*h))) := by
  field_simp

theorem pairing_pointwise (A X : Row p) (q w : Four p) (d : Shifts p) :
    (p:ℝ) * oct A X (q,w) *
      fourDensity X (tx (q,w)) ((q.1.1.1,q.1.2.1,q.2.1.1) + d) =
    base X (w,d) * (firstPair A X (w,d) q.1 * secondPair X (w,d) q.2) := by
  have he : tx (q,w) - (q.1.1.1+d.1) - (q.1.2.1+d.2.1) - (q.2.1.1+d.2.2) =
      q.2.2.1 + last (w,d) := by simp only [last,tx,sx,absc]; abel
  have ht (Y : Row p) (u : Pt p) (e : F) :
      atom (tilt Y X e) u = atom Y u * square (col X) (u.1+e) := by
    unfold atom tilt
    ring
  simp only [oct,quad,both,fourDensity,Prod.fst_add,Prod.snd_add,he,base,firstPair,secondPair,ht]
  exact regroup _ _ _ _ _ _ _ _ _ _ prime_pos

theorem pairing (A X : Row p) (f : Eight p → ℝ) :
    (p:ℝ) * integral A X f = ∑ z, base X z *
      ∑ v, ∑ u, firstPair A X z u * secondPair X z v * f ((u,v),z.1) := by
  have he (q w : Four p) : (p:ℝ) *
      (oct A X (q,w) * proj tx (oct X X) (tx (q,w)) * f (q,w)) =
      ∑ d, base X (w,d) * (firstPair A X (w,d) q.1 * secondPair X (w,d) q.2 * f (q,w)) := by
    rw [proj_oct,mul_sum,sum_mul,mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.addLeft (q.1.1.1,q.1.2.1,q.2.1.1)) _ _ fun d => ?_
    rw [show Equiv.addLeft (q.1.1.1,q.1.2.1,q.2.1.1) d = (q.1.1.1,q.1.2.1,q.2.1.1)+d by rfl]
    rw [← mul_assoc,← pairing_pointwise,← mul_assoc,← mul_assoc]
  rw [integral,Fintype.sum_prod_type,sum_comm,mul_sum,Fintype.sum_prod_type
    (fun z : Data p => base X z * ∑ v, ∑ u,
      firstPair A X z u * secondPair X z v * f ((u,v),z.1))]
  simp only [mul_sum,he]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]

theorem base_sum {X : Row p} (hx : Mask.Row X) : ∑ z, base X z ≤ 1 := by
  rw [Fintype.sum_prod_type]
  simp only [base,sum_const,nsmul_eq_mul,card_univ,Shifts,Fintype.card_prod,ZMod.card,
    Nat.cast_mul]
  have hp := prime_pos (p := p)
  calc
    _ = ∑ w, quad X X w := sum_congr rfl fun w _ => by field_simp
    _ ≤ _ := by rw [quad_sum]; exact pow_le_one₀ (mass_bounds hx).1 (mass_bounds hx).2

end Scales.Double.Guard
