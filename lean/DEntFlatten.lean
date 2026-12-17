import DEntWidth
import DEntAnchors
import ManyForms

/-!
# A common stride for separate families of forms

At each degree all lists are processed together. The subbox of high
density is then selected independently for each input domain.
-/

noncomputable section
namespace Scales.Double.Records
open Finset Function Scales.Upper Real
open scoped Classical BigOperators

variable {p : ℕ} {I J : Type} [DecidableEq I] [DecidableEq J]
local notation "F" => ZMod p
open Scales.Upper.Boxes
variable [Fintype I] [Fact p.Prime]
variable {B : Box I p} {D : Domain I p} {δ : ℝ}

variable {e w W n K d : ℕ}

omit [DecidableEq I] in
theorem dense_cut (hd : Dense B D δ) (he : 1 ≤ e) (hw : 1 ≤ w)
    (h : ∀ i, e*w ≤ B.m i) :
    ∃ C : Box I p, C.Step B e ∧ Dense C D δ ∧ ∀ i, w ≤ C.m i ∧ C.m i < 2*w := by
  obtain ⟨P,hP⟩ := B.cut he hw h
  have hn : (univ : Finset P.I).Nonempty := by
    obtain ⟨x,hx⟩ := B.points_nonempty
    obtain ⟨j,_,_⟩ := P.cover x (B.mem_points.mp hx)
    exact ⟨j,mem_univ _⟩
  by_contra he'
  have hlt (j : P.I) : (((P.child j).points.filter D).card : ℝ) <
      δ * (P.child j).points.card := by
    by_contra! hge
    exact he' ⟨P.child j,(hP j).1,hge,(hP j).2⟩
  have hs := sum_lt_sum_of_nonempty hn (fun j _ => hlt j)
  have heq := P.sum_children (fun z => if D z then (1:ℝ) else 0)
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at heq
  rw [heq, ← mul_sum, ← Nat.cast_sum, P.card_sum] at hs
  exact hs.not_ge hd

variable {ι Q : Type} [Fintype ι]

omit [DecidableEq I] in
theorem flatten (C : Q → Box I p) (E : Q → Domain I p)
    (hD : ∀ j, Dense (C j) (E j) δ)
    (σ : ι → Q) (f : ι → Form I p d) (hn : d ≤ n)
    (hq : Fintype.card ι * (n+1)^d + 1 ≤ K) (hw : 2 ≤ w) (hwW : w ≤ W)
    (hW : n+8 ≤ W) (hm : ∀ j i, W ^ power n K d ≤ (C j).m i) :
    ∃ e : ℕ, 1 ≤ e ∧ e*w ≤ W ^ power n K d ∧ ∃ R : Q → Box I p,
      (∀ j, (R j).Step (C j) e ∧ Dense (R j) (E j) δ ∧
        ∀ i, w ≤ (R j).m i ∧ (R j).m i < 2*w) ∧
      ∀ t x, x ∈ (R (σ t)).carrier →
        Quiet (((R (σ t)).v:F) * (f t).val x) (1/(W:ℝ)) := by
  induction d generalizing ι C W with
  | zero =>
    simp only [pow_zero, mul_one] at hq
    obtain ⟨e,he,he',hq'⟩ := Quiet.power (k:=1) le_rfl (by omega : 8 ≤ W)
      (fun t => ((C (σ t)).v:F) * (f t).a)
    have hcut : e*w ≤ W ^ power n K 0 := by
      apply (Nat.mul_le_mul he' hwW).trans
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (power_base n hq)
    choose R hR using fun j => dense_cut (hD j) he (show 1 ≤ w by omega)
      (fun i => hcut.trans (hm j i))
    refine ⟨e,he,hcut,R,hR,fun t x _ => ?_⟩
    rw [Form.val_zero, (hR _).1.2.1, Nat.cast_mul, mul_comm ((C (σ t)).v:F), mul_assoc]
    simpa only [pow_one] using hq' t
  | succ d ih =>
    let U := (W^2) ^ power n K d
    let R := (2*U)^(d+2)*W^2
    have hwu : W^2 ≤ U := Nat.le_self_pow (power_pos _ _ _).ne' _
    have hu : 1 ≤ U := by nlinarith
    have hr : 8 ≤ R := (by nlinarith : 8 ≤ W^2).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
    obtain ⟨e,he,he',ht⟩ := Quiet.power (by omega : 1 ≤ d+2) hr
      (fun t => (f t).lead (C (σ t)).v)
    have hq₀ : Fintype.card ι + 1 ≤ K :=
      le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity)) _) hq
    have hcut : e*U ≤ W ^ power n K (d+1) :=
      (Nat.mul_le_mul_right U he').trans (width hn hq₀ (by omega))
    choose P hP using fun j => dense_cut (hD j) he hu (fun i => hcut.trans (hm j i))
    have hq' : Fintype.card (ι × Fin (d+1)) * (n+1)^d + 1 ≤ K := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact count_room hn hq
    obtain ⟨l,hl,hl',D,hR,hf⟩ := ih P (fun j => (hP j).2.1)
      (fun t : ι × Fin (d+1) => σ t.1)
      (fun t => (f t.1).lower (P (σ t.1)) t.2)
      (by omega) hq' (hwW.trans (Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) W))
      (hW.trans (Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) W))
      (fun j i => ((hP j).2.2 i).1)
    refine ⟨e*l, Nat.mul_pos he hl, ?_, D, fun j =>
      ⟨(hR j).1.trans (hP j).1,(hR j).2⟩,fun t x hx => ?_⟩
    · rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ hl').trans hcut
    exact combine (by omega : d+2 ≤ W)
      (top_quiet (f t) ⟨l,(hR _).1⟩ (hP _).1.2.1 hu (by omega : 1 ≤ W)
        (fun a => ((hP _).2.2 a).2) (fun a => hw.trans ((hR _).2.2 a).1) (ht t) x hx)
      (fun a => hf (t,a) x hx)

#print axioms flatten

end Scales.Double.Records
