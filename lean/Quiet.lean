import MonomialReturn
import Mathlib.Data.ZMod.Basic

/-! Integer representatives of small phases in a cyclic group. -/

noncomputable section
namespace Scales.Upper
open Finset Return

variable {p : ℕ}

def Quiet (x : ZMod p) (δ : ℝ) : Prop :=
  ∃ b : ℤ, (b : ZMod p) = x ∧ |(b:ℝ)| ≤ δ*p

namespace Quiet

variable {x y : ZMod p} {δ ε : ℝ}

theorem mono (h : Quiet x δ) (he : δ ≤ ε) : Quiet x ε := by
  obtain ⟨b,hb,hb'⟩ := h
  exact ⟨b,hb,hb'.trans (mul_le_mul_of_nonneg_right he (by positivity))⟩

theorem add (h : Quiet x δ) (g : Quiet y ε) : Quiet (x+y) (δ+ε) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := g
  refine ⟨a+b, by simp, ?_⟩
  rw [Int.cast_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem scale (h : Quiet x δ) (n : ℕ) : Quiet ((n:ZMod p)*x) (n*δ) := by
  obtain ⟨a,rfl,ha⟩ := h
  refine ⟨n*a, by simp, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast, mul_assoc]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

theorem total {ι : Type} (s : Finset ι) (f : ι → ZMod p)
    (hf : ∀ i ∈ s, Quiet (f i) δ) : Quiet (∑ i ∈ s, f i) (s.card*δ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert a s ha ih =>
    rw [sum_insert ha,card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ δ]
    exact (hf a (mem_insert_self _ _)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

variable [NeZero p]

theorem near_val (h : Quiet x δ) : near (x.val / (p:ℝ)) δ := by
  obtain ⟨b,hb,hb'⟩ := h
  have hp : 0 < (p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hd : (p:ℤ) ∣ (x.val:ℤ) - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, hb, sub_self]
  obtain ⟨a,ha⟩ := hd
  have he : (x.val:ℝ) - b = p*a := by exact_mod_cast ha
  refine ⟨a, ?_⟩
  rw [show x.val / (p:ℝ) - a = (b:ℝ)/p by field_simp; linarith, abs_div, abs_of_pos hp,
    div_le_iff₀ hp]
  exact hb'

theorem of_near_mul {n : ℕ} (h : near ((n:ℝ) * ((x.val:ℝ)/p)) δ) :
    Quiet ((n:ZMod p)*x) δ := by
  obtain ⟨a,ha⟩ := h
  refine ⟨(n:ℤ)*x.val - a*p,by simp,?_⟩
  push_cast
  have hp : 0 < (p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  rw [show (n:ℝ)*x.val - a*p = (n*((x.val:ℝ)/p) - a)*p by field_simp,
    abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right ha hp.le

theorem power {k R : ℕ} {ι : Type} [Fintype ι] (hk : 1 ≤ k) (hR : 8 ≤ R)
    (u : ι → ZMod p) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ R ^ exponent (Fintype.card ι + 1) k ∧
      ∀ i, Quiet ((n:ZMod p)^k*u i) (1/(R:ℝ)) := by
  let f := Fintype.equivFin ι
  let θ (i : Fin (Fintype.card ι + 1)) : ℝ :=
    Fin.cases 0 (fun j => ((u (f.symm j)).val:ℝ)/p) i
  obtain ⟨n,hn,hn',h⟩ := monomial hk (by omega) hR θ
  refine ⟨n,hn,hn',fun i => ?_⟩
  have he := h (f i).succ
  simp only [θ, Fin.cases_succ, Equiv.symm_apply_apply] at he
  rw [← Nat.cast_pow]
  apply of_near_mul
  rw [Nat.cast_pow]
  exact he

#print axioms power
#print axioms near_val
end Quiet
end Scales.Upper
