import LHForm
import LHScales

/-! The full single-layer detection theorem. -/
noncomputable section
namespace Scales.Convolution.Hankel
open Finset
open scoped Classical

theorem detect : Detect := by
  intro n N D B r T _ hn hd hN hb hT hD z hs hu hl
  have hd0 : 0 < D := by omega
  have hc : D ≤ D^n := Nat.le_self_pow (by omega) _
  have hc' : D^n ≤ 2*n*D^n := Nat.le_mul_of_pos_left _ (by omega)
  have hbase : 2*n*D^n + 2 ≤ B := (Nat.le_self_pow (by decide : 8 ≠ 0) _).trans hb
  have hB : D+2 ≤ B := by omega
  have hbb : 1 < (B:ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hbd : 2*n*D*D ≤ B := by
    refine le_trans ?_ hb
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 8))
    rw [sq]
    exact Nat.mul_le_mul
      ((Nat.mul_le_mul_left (2*n) hc).trans (by omega)) (by omega)
  let f : Grid n D → ℝ := z ∘ embed N
  obtain ⟨x,hx⟩ := hl
  have hxin : ∀ v, (x v).val < D := by
    by_contra h
    simp [hs _ h] at hx
    exact (not_lt_of_ge hx) zero_lt_one
  let i : Grid n D := fun v => ⟨(x v).val, hxin v⟩
  have hi : f i = z x := congrArg z (funext fun v => ZMod.natCast_zmod_val (x v))
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun i => |f i|) ⟨i,mem_univ i⟩
  have hl' : 1 ≤ |f k| * (B:ℝ)^(3*r*D^n) := by
    rw [← hi] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (hk i (mem_univ i)) (by positivity))
  obtain ⟨j,hj,g,hg,hsize,hup,hlo⟩ :=
    choose_axes hn hd hbb hT hD (hu (embed N k)) hl'
  have hG : 0 < 2^g := by positivity
  obtain ⟨ej,en⟩ := mem_Icc.mp hj
  obtain ⟨lo,up⟩ := energy_bounds hd hB ej hG (by omega) f k
    (fun i => hk i (mem_univ _)) hn
  have hS : 0 ≤ energy B j (2^g) f := sum_nonneg (fun _ _ => sq_nonneg _)
  obtain ⟨a,ha,hlo',hup'⟩ := crossing hbb hn hd hG (abs_nonneg (f k)) hS hup hlo lo up
  let h := a / D^j
  have hpow : 0 < D^j := pow_pos hd0 _
  have hh : h ≤ 300*n := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact ha)
  obtain ⟨p,hp,_⟩ := digits hd en _ (Nat.mod_lt a hpow)
  obtain ⟨lower,upper⟩ := form_bounds (h := h) hN hd hB hbd hG z hs p _ hp
  have hsum : h*D^j+a%D^j=a := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.mod_add_div _ _
  rw [hsum] at lower upper
  refine ⟨j,hj,g,hg,h,hh,slot N p,?_,?_,hsize⟩
  · exact hlo'.trans (mul_le_mul_of_nonneg_right lower (by positivity))
  · refine (mul_le_mul_of_nonneg_right upper (by positivity : 0 ≤ (B:ℝ)^2)).trans ?_
    rw [mul_right_comm _ (2:ℝ)]
    apply le_trans _ (one_mul (2:ℝ)).le
    exact mul_le_mul_of_nonneg_right hup' (by norm_num)

#print axioms support
#print axioms detect
end Scales.Convolution.Hankel
