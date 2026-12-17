import DEntFlatten
import DEntReady

/-!
# Localizing one more level of the guard hierarchy

Re-interpolate the earlier levels along with the new functions. Their
guards are also quiet, and the interpolation uses common anchors within
each box. Separate boxes share a step and retain their own densities.
-/

noncomputable section
namespace Scales.Double.Records
open Finset Function Scales.Upper Real Scales.Upper.Boxes
open scoped Classical BigOperators

variable {p n K W m L : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q]
local notation "F" => ZMod p
local notation "Y" => Fin n → ZMod p
variable {v : ZMod p} {δ b : ℝ}

def count (q L n : ℕ) := q*L*2^n*(n+1)^n + 1

def expense (K n : ℕ) := 7 * power n K n

theorem expense_pos (K n : ℕ) : 0 < expense K n := Nat.mul_pos (by decide) (power_pos _ _ _)

def mulForm (v : F) (f : Form (Fin n) p n) : Form (Fin n) p n :=
  {f with a := v*f.a}

omit [Fact p.Prime] in
theorem scale_forms (v : F) (g : Terms n → Form (Fin n) p n) (x : Y) :
    ∑ t, (mulForm v (g t)).val x = v * ∑ t, (g t).val x := by
  simp only [mulForm, Form.val, mul_sum, mul_assoc]

omit [Fact p.Prime] in
theorem terms_small {a : F} {g : Terms n → F} (hW : 2 ≤ W) (hn : 2^n ≤ W)
    (h : ∀ t, Quiet (a * g t) (1/((W^7:ℕ):ℝ))) :
    Quiet (a * ∑ t, g t) (1/(W:ℝ)^6) := by
  rw [mul_sum]
  apply (Quiet.total _ _ fun t _ => h t).mono
  have hw : 0 < (W:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [card_univ, show Fintype.card (Terms n) = 2^n by simp [Terms]]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity))
  rw [Nat.cast_pow]
  apply le_of_eq
  field_simp

omit [Fact p.Prime] in
theorem list_size (S : Q → Finset (Node (Fin n) p)) (h : ∀ j, (S j).card ≤ L) :
    Fintype.card ((j : Q) × (↥(S j) × Terms n)) * (n+1)^n + 1 ≤
      count (Fintype.card Q) L n := by
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe, Terms,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← sum_mul]
  have hh : ∑ j, (S j).card ≤ Fintype.card Q * L := by
    simpa using sum_le_sum (s := univ) (fun j _ => h j)
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)) _

theorem forms_for_level (C : Box (Fin n) p) (D : Domain (Fin n) p)
    (S : Finset (Node (Fin n) p)) (h : Certified v b D S)
    (hs : Sized C W) (hw : n+8 ≤ W) (hb : 2*exp b ≤ (W:ℝ))
    (hq : ∀ x, D x → Good (v*(C.v:F)) S m W x)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hD : Dense C D δ) (hδ : 4 ≤ decay n δ * W) :
    ∃ (E : Domain (Fin n) p) (g : ↥S → Terms n → Form (Fin n) p n),
      (∀ x, E x → D x) ∧ Dense C E (decay n δ) ∧
      ∀ f : ↥S, f.val.axes.card < m+1 → ∀ x ∈ C.points, E x →
        ∑ t, (g f t).val x = f.val.val x := by
  have hm (i : Fin n) : 4 ≤ decay (univ : Finset (Fin n)).card δ * C.m i := by
    rw [card_univ, Fintype.card_fin]
    exact hδ.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs i).1)
      (decay_bounds n hd hd').1.le)
  have hi := interpolate univ hd hd' hD hm
  rw [card_univ, Fintype.card_fin] at hi
  obtain ⟨E,hE,he,hh⟩ := hi
  have hg (f : ↥S) : ∃ g : Terms n → Form (Fin n) p n, f.val.axes.card < m+1 →
      ∀ x ∈ C.points, E x → ∑ t, (g t).val x = f.val.val x := by
    by_cases hfm : f.val.axes.card < m+1
    · obtain ⟨g,hg⟩ := hh _ (ready h hs (by omega) hb hq f.property (Nat.lt_succ_iff.mp hfm))
      exact ⟨g,fun _ => hg⟩
    exact ⟨fun _ => ⟨0,id,fun _ => 0,fun _ => 0⟩,fun he => (hfm he).elim⟩
  choose g hg' using hg
  exact ⟨E,g,hE,he,hg'⟩

theorem Dense.mono {B : Box (Fin n) p} {D E : Domain (Fin n) p} (h : Dense B D δ)
    (he : ∀ x ∈ B.points, D x → E x) : Dense B E δ :=
  le_trans h (Nat.cast_le.mpr (card_le_card fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,he x (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩))

theorem lift_level (C : Q → Box (Fin n) p) (D : Q → Domain (Fin n) p)
    (S : Q → Finset (Node (Fin n) p)) (h : ∀ j, Certified v b (D j) (S j))
    (hl : ∀ j, (S j).card ≤ L) (hk : K = count (Fintype.card Q) L n)
    (hs : ∀ j, Sized (C j) (W^expense K n))
    (hw : n+8 ≤ W) (hn : 2^n ≤ W) (hb : 2*exp b ≤ (W:ℝ))
    (hq : ∀ j x, D j x → Good (v*((C j).v:F)) (S j) m (W^expense K n) x)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hD : ∀ j, Dense (C j) (D j) δ)
    (hδ : 4 ≤ decay n δ * W) :
    ∃ e : ℕ, 1 ≤ e ∧ e*W ≤ W^expense K n ∧ ∃ R : Q → Box (Fin n) p,
      ∀ j, (R j).Step (C j) e ∧ Sized (R j) W ∧
        Dense (R j) (fun x => D j x ∧ Good (v*((R j).v:F)) (S j) (m+1) W x) (decay n δ) := by
  have hw' : W ≤ W^expense K n := Nat.le_self_pow (expense_pos _ _).ne' _
  have hδ' := hδ.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw')
    (decay_bounds n hd hd').1.le)
  choose E g hg using fun j => forms_for_level (C j) (D j) (S j) (h j)
    (hs j) (hw.trans hw') (hb.trans (Nat.cast_le.mpr hw')) (hq j) hd hd' (hD j) hδ'
  let T := (j : Q) × (↥(S j) × Terms n)
  let a (t : T) := mulForm v (g t.1 t.2.1 t.2.2)
  have h₇ : W ≤ W^7 := Nat.le_self_pow (by decide : (7:ℕ) ≠ 0) _
  obtain ⟨e,he,hwe,R,hR,hh⟩ := flatten C E (fun j => (hg j).2.1)
    (fun t : T => t.1) a le_rfl ((list_size S hl).trans_eq hk.symm)
    (by omega : 2 ≤ W) h₇ (hw.trans h₇)
    (fun j i => by rw [← pow_mul]; exact (hs j i).1)
  rw [← pow_mul] at hwe
  refine ⟨e,he,hwe,R,fun j => ⟨(hR j).1,(hR j).2.2,?_⟩⟩
  apply Dense.mono (hR j).2.1
  intro x hxr hxe
  have hxc : x ∈ (C j).points :=
    (C j).mem_points.mpr (Box.Subbox.subset ⟨e,(hR j).1⟩ ((R j).mem_points.mp hxr))
  refine ⟨(hg j).1 x hxe,?_⟩
  intro f hf hfm
  let t : ↥(S j) := ⟨f,hf⟩
  have hsum := (hg j).2.2 t hfm x hxc hxe
  change ∑ u, (g j t u).val x = f.val x at hsum
  rw [mul_comm v, mul_assoc, ← hsum, ← scale_forms]
  exact terms_small (by omega) hn (fun u => hh ⟨j,t,u⟩ x ((R j).mem_points.mp hxr))

#print axioms lift_level

end Scales.Double.Records
