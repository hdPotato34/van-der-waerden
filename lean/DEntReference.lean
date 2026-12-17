import DEntLevel

/-!
# Common reference boxes

The width W is a target parameter. The hypotheses give an explicit
integer power of W required for the starting side and an explicit
density after all guard levels. Densities are measured separately
inside each member of the family.
-/

noncomputable section
namespace Scales.Double.Records
open Finset Function Scales.Upper Real Scales.Upper.Boxes
open scoped Classical BigOperators

variable {p n K W m L : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q]
local notation "F" => ZMod p
local notation "Y" => Fin n → ZMod p
variable {v : ZMod p} {δ b : ℝ}

def retained (n : ℕ) (δ : ℝ) : ℕ → ℝ
  | 0 => δ
  | t+1 => decay n (retained n δ t)

def widthCost (q L n : ℕ) := expense (count q L n) n ^ (n+1)

theorem retained_bounds (n m : ℕ) (hd : 0 < δ) (hd' : δ ≤ 1) :
    0 < retained n δ m ∧ retained n δ m ≤ 1 := by
  induction m with
  | zero => exact ⟨hd,hd'⟩
  | succ m ih =>
    have hh := decay_bounds n ih.1 ih.2
    exact ⟨hh.1,hh.2.trans ih.2⟩

theorem levels (B : Q → Box (Fin n) p) (D : Q → Domain (Fin n) p)
    (S : Q → Finset (Node (Fin n) p)) (h : ∀ j, Certified v b (D j) (S j))
    (hl : ∀ j, (S j).card ≤ L) (hk : K = count (Fintype.card Q) L n)
    (hw : n+8 ≤ W) (hn : 2^n ≤ W) (hb : 2*exp b ≤ (W:ℝ))
    (hd : 0 < δ) (hd' : δ ≤ 1) (hD : ∀ j, Dense (B j) (D j) δ)
    (hδ : 4 ≤ retained n δ m * W)
    (hm : ∀ j i, W^(expense K n ^ m) ≤ (B j).m i) :
    ∃ e : ℕ, 1 ≤ e ∧ e*W ≤ W^(expense K n ^ m) ∧ ∃ R : Q → Box (Fin n) p,
      ∀ j, (R j).Step (B j) e ∧ Sized (R j) W ∧
        Dense (R j) (fun x => D j x ∧ Good (v*((R j).v:F)) (S j) m W x) (retained n δ m) := by
  induction m generalizing W with
  | zero =>
    rw [pow_zero, pow_one]
    choose R hR using fun j => dense_cut (hD j) (show 1 ≤ 1 by omega) (show 1 ≤ W by omega)
      (fun i => by simpa using hm j i)
    refine ⟨1,le_rfl,by simp,R,fun j => ⟨(hR j).1,(hR j).2.2,?_⟩⟩
    apply Dense.mono (hR j).2.1
    exact fun x _ hx => ⟨hx,fun f _ hf => (Nat.not_lt_zero _ hf).elim⟩
  | succ m ih =>
    let U := W ^ expense K n
    have hu : W ≤ U := Nat.le_self_pow (expense_pos K n).ne' _
    have hd₀ := retained_bounds n m hd hd'
    have hd₁ := decay_bounds n hd₀.1 hd₀.2
    have hs : 4 ≤ retained n δ m * U := hδ.trans
      (mul_le_mul hd₁.2 (Nat.cast_le.mpr hu) (Nat.cast_nonneg _) hd₀.1.le)
    have he : W^(expense K n ^ (m+1)) = U^(expense K n ^ m) := by
      rw [pow_succ' (expense K n) m, pow_mul]
    rw [he] at hm ⊢
    obtain ⟨e,he₀,he₁,C,hC⟩ := ih (hw.trans hu) (hn.trans hu)
      (hb.trans (Nat.cast_le.mpr hu)) hs hm
    let E (j : Q) (x : Y) := D j x ∧ Good (v*((C j).v:F)) (S j) m U x
    have hh (j : Q) : Certified v b (E j) (S j) :=
      (h j).mono le_rfl (fun _ h => h.1)
    obtain ⟨l,hl₀,hl₁,R,hR⟩ := lift_level C E S hh hl hk (fun j => (hC j).2.1)
      hw hn hb (fun _ _ h => h.2) hd₀.1 hd₀.2 (fun j => (hC j).2.2) hδ
    refine ⟨e*l,Nat.mul_pos he₀ hl₀,?_,R,fun j =>
      ⟨(hR j).1.trans (hC j).1,(hR j).2.1,?_⟩⟩
    · rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ hl₁).trans he₁
    exact Dense.mono (hR j).2.2 (fun _ _ hx => ⟨hx.1.1,hx.2⟩)

theorem reference (B : Q → Box (Fin n) p) (D : Q → Domain (Fin n) p)
    (S : Q → Finset (Node (Fin n) p)) (h : ∀ j, Certified v b (D j) (S j))
    (hl : ∀ j, (S j).card ≤ L) (hv : ∀ j, (B j).v = 1)
    (hw : n+8 ≤ W) (hn : 2^n ≤ W) (hb : 2*exp b ≤ (W:ℝ))
    (hd : 0 < δ) (hd' : δ ≤ 1) (hD : ∀ j, Dense (B j) (D j) δ)
    (hδ : 4 ≤ retained n δ (n+1) * W)
    {N : ℕ} (hN : W^widthCost (Fintype.card Q) L n ≤ N)
    (hm : ∀ j i, N ≤ (B j).m i) :
    ∃ e : ℕ, 1 ≤ e ∧ e*W ≤ N ∧ ∃ R : Q → Box (Fin n) p,
      ∀ j, (R j).Step (B j) e ∧ Sized (R j) W ∧
        Dense (R j) (fun x => D j x ∧
          ∀ f ∈ S j, Quiet (v*(e:F)*f.val x) (1/(W:ℝ)^6)) (retained n δ (n+1)) := by
  obtain ⟨e,he,he',R,hR⟩ := levels B D S h hl rfl hw hn hb hd hd' hD hδ
    (fun j i => hN.trans (hm j i))
  refine ⟨e,he,he'.trans hN,R,fun j => ⟨(hR j).1,(hR j).2.1,?_⟩⟩
  apply Dense.mono (hR j).2.2
  intro x _ hx
  refine ⟨hx.1,fun f hf => ?_⟩
  have hfn : f.axes.card < n+1 := Nat.lt_succ_of_le
    ((card_le_univ _).trans_eq (Fintype.card_fin n))
  have hq := hx.2 f hf hfn
  rwa [(hR j).1.2.1,hv,one_mul] at hq

#print axioms reference

end Scales.Double.Records
