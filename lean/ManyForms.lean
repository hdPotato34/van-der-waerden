import Form
import FormBudget
import Mathlib.Tactic.Choose

/-! A single stride for a family of products of affine factors.
No restrictions on how axes are shared between different forms. -/

namespace Scales.Upper.Boxes
open Finset Return
noncomputable section

variable {α ι : Type} {p d e v W U w K : ℕ}

private lemma further {C D : Box α p} (h : D.Step C e)
    (a : α) (ha : 2 ≤ D.m a) : e < C.m a := by
  obtain ⟨_,_,s,hs⟩ := h
  have hh := (hs a).2 1 ha
  omega

theorem top_quiet {C D : Box α p} (f : Form α p (d+1))
    (h : D.Subbox C) (hv : C.v = v*e)
    (hU : 1 ≤ U) (hW : 1 ≤ W)
    (hC : ∀ i, C.m i < 2*U) (hD : ∀ i, 2 ≤ D.m i)
    (ht : Quiet ((e:ZMod p)^(d+2) * f.lead v)
      (1/(((2*U)^(d+2)*W^2:ℕ):ℝ))) (z) (hz : z ∈ D.carrier) :
    Quiet ((D.v:ZMod p) * f.top C z) (1/(W:ℝ)^2) := by
  have hz' := h.subset hz
  obtain ⟨k,hk⟩ := h
  have hku := (further hk (f.axis 0) (hD _)).le.trans (hC _).le
  obtain ⟨x,hx,rfl⟩ := C.mem_carrier.mp hz'
  let a := ∏ i, x (f.axis i)
  have ha : a ≤ (2*U)^(d+1) := by
    have hh := prod_le_prod (s:=univ) (f:=fun i => x (f.axis i)) (g:=fun _ => 2*U)
      (fun i _ => ((hx _).trans (hC _)).le)
    simpa [a] using hh
  have hka : k*a ≤ (2*U)^(d+2) :=
    (Nat.mul_le_mul hku ha).trans (pow_succ' _ _).symm.le
  rw [hk.2.1, Nat.cast_mul, mul_comm (C.v:ZMod p), mul_assoc, Form.top_point f e v hv]
  apply ((ht.scale a).scale k).mono
  rw [← mul_assoc, ← Nat.cast_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hka :
    ((k*a:ℕ):ℝ) ≤ (((2*U)^(d+2):ℕ):ℝ)) (by positivity))
  rw [Nat.cast_mul, Nat.cast_pow W]
  apply le_of_eq
  field_simp

lemma combine {f : Form α p (d+1)} {C D : Box α p} {z : α → ZMod p}
    (hW : d+2 ≤ W) (ht : Quiet ((D.v:ZMod p) * f.top C z) (1/(W:ℝ)^2))
    (hs : ∀ j, Quiet ((D.v:ZMod p) * (f.lower C j).val z) (1/((W^2:ℕ):ℝ))) :
    Quiet ((D.v:ZMod p) * f.val z) (1/(W:ℝ)) := by
  rw [f.decompose C, mul_add, mul_sum]
  apply (ht.add (Quiet.total univ _ fun i _ => hs i)).mono
  have hw : 0 < W := by omega
  rw [card_univ,Fintype.card_fin,Nat.cast_pow]
  have hw' : (d:ℝ)+2 ≤ W := by exact_mod_cast hW
  push_cast
  field_simp
  linarith

variable [Fintype α] [NeZero p] [Fintype ι]

theorem many (B : Box α p) (f : ι → Form α p d) (hK : d+8 ≤ K)
    (hq : Fintype.card ι + 1 ≤ K) (hw : 2 ≤ w) (hwW : w ≤ W)
    (hW : d+8 ≤ W) (hm : ∀ i, W ^ fuel K d ≤ B.m i) :
    ∃ P : Partition B, ∀ j, (∀ i, w ≤ (P.child j).m i ∧ (P.child j).m i < 2*w) ∧
      (P.child j).v * w ≤ B.v * W ^ fuel K d ∧
      ∀ i z, z ∈ (P.child j).carrier →
        Quiet (((P.child j).v:ZMod p) * (f i).val z) (1/(W:ℝ)) := by
  classical
  induction d generalizing ι B K W with
  | zero =>
    obtain ⟨e,he,he',hq'⟩ := Quiet.power (k:=1) le_rfl (by omega : 8 ≤ W)
      (fun i => (B.v:ZMod p)*(f i).a)
    have hcut (a) : e*w ≤ B.m a := by
      apply (Nat.mul_le_mul he' hwW).trans
      rw [← pow_succ]
      exact (Nat.pow_le_pow_right (by omega) (fuel_base (by omega) hq)).trans (hm a)
    obtain ⟨P,hP⟩ := B.cut he (by omega) hcut
    refine ⟨P,fun j => ⟨(hP j).2, ?_, fun i z _ => ?_⟩⟩
    · rw [(hP j).1.2.1, mul_assoc]
      apply Nat.mul_le_mul_left
      apply (Nat.mul_le_mul he' hwW).trans
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (fuel_base (by omega) hq)
    rw [Form.val_zero, (hP j).1.2.1, Nat.cast_mul, mul_comm (B.v:ZMod p), mul_assoc]
    simpa only [pow_one] using hq' i
  | succ d ih =>
    let U := (W^2) ^ fuel (K^2) d
    let R := (2*U)^(d+2)*W^2
    have hk : 1 ≤ K := by omega
    have hw' : 8 ≤ W := by omega
    have hwu : W^2 ≤ U := Nat.le_self_pow
      (by have := fuel_pos (K:=K^2) (Nat.one_le_iff_ne_zero.mpr (by positivity)) d; omega) _
    have hu : 1 ≤ U := by nlinarith
    have hr : 8 ≤ R := (by nlinarith : 8 ≤ W^2).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
    obtain ⟨e,he,he',ht⟩ := Quiet.power (by omega : 1 ≤ d+2) hr (fun i => (f i).lead B.v)
    have hcut (a) : e*U ≤ B.m a :=
      (Nat.mul_le_mul_right _ he').trans ((width_succ (by omega : d+9 ≤ K) hq hw').trans (hm a))
    obtain ⟨P,hP⟩ := B.cut he hu hcut
    have hq' : Fintype.card (ι × Fin (d+1)) + 1 ≤ K^2 := by
      rw [Fintype.card_prod, Fintype.card_fin]
      nlinarith
    have hi (j : P.I) := ih (P.child j)
      (fun t : ι × Fin (d+1) => (f t.1).lower (P.child j) t.2)
      (by nlinarith : d+8 ≤ K^2) hq' (by nlinarith : w ≤ W^2)
      (by nlinarith) (fun i => ((hP j).2 i).1)
    choose Q hQ using hi
    refine ⟨P.bind Q, ?_⟩
    rintro ⟨j,l⟩
    refine ⟨(hQ j l).1, ?_, fun i z hz => ?_⟩
    · apply le_trans (hQ j l).2.1
      rw [(hP j).1.2.1,mul_assoc]
      apply Nat.mul_le_mul_left
      exact (Nat.mul_le_mul_right U he').trans (width_succ (by omega : d+9 ≤ K) hq hw')
    exact combine (by omega : d+2 ≤ W)
      (top_quiet (f i) ((Q j).sub l) (hP j).1.2.1 hu (by omega : 1 ≤ W)
        (fun a => ((hP j).2 a).2) (fun a => hw.trans ((hQ j l).1 a).1) (ht i) z hz)
      (fun a => (hQ j l).2.2 (i,a) z hz)

#print axioms many
end
end Scales.Upper.Boxes
