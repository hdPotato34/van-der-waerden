import DEntAnchors

/-!
# Multilinear interpolation on a common subset

The subset is chosen before the functions. The expression for every
line-affine function there is a sum of 2^s products of s affine factors.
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

abbrev Terms (d : ℕ) := Fin d → Bool

def AffineHits (B : Box I p) (D : Domain I p) (f : (I → F) → F) (i : I) :=
  ∀ x, D x → ∃ a b : F, ∀ t ∈ B.axis i, D (update x i t) →
    f (update x i t) = a + b*t

def Fits (B : Box I p) (D : Domain I p) (s : Finset I) (f : (I → F) → F) :=
  Depends D (⟨s,f⟩ : Node I p) ∧ ∀ i ∈ s, AffineHits B D f i

variable {s : Finset I} {i : I} {u v : ZMod p} {f : (I → ZMod p) → ZMod p}

omit [Fintype I] [Fact p.Prime] in
theorem Fits.fix (hf : Fits B D (insert i s) f) (hi : i ∉ s)
    (a : F) (ha : a = u ∨ a = v) :
    Fits B (triple D i u v) s (fun x => f (update x i a)) := by
  have hit (x) (hx : triple D i u v x) : D (update x i a) := by
    rcases ha with rfl | rfl
    · exact hx.2.1
    · exact hx.2.2
  constructor
  · intro x hx y hy he
    apply hf.1 _ (hit x hx) _ (hit y hy)
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · simp
    · have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [update_of_ne hji, he j hj]
  intro j hj x hx
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  obtain ⟨c,d,hcd⟩ := hf.2 j (mem_insert_of_mem hj) _ (hit x hx)
  refine ⟨c,d,fun t ht hdt => ?_⟩
  have he := hit _ hdt
  dsimp only
  rw [update_comm hji] at he ⊢
  exact hcd t ht he

def extend (u v : F) (i : I) {d : ℕ} (g h : Terms d → Form I p d)
    (ω : Terms (d+1)) : Form I p (d+1) :=
  if ω 0 then (g (Fin.tail ω)).insert i (u-v)⁻¹ (-v*(u-v)⁻¹)
  else (h (Fin.tail ω)).insert i (v-u)⁻¹ (-u*(v-u)⁻¹)

theorem mul_inv {x : F} (hx : x ≠ 0) : x*x⁻¹ = 1 := by
  have hc : Nat.Coprime x.val p := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr
    intro h
    exact hx ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _)))
  have hu := (ZMod.isUnit_iff_coprime x.val p).mpr hc
  rw [ZMod.natCast_zmod_val] at hu
  exact ZMod.mul_inv_of_unit _ hu

omit [Fintype I] [DecidableEq I] in
theorem extend_sum {d : ℕ} (g h : Terms d → Form I p d) (huv : u ≠ v)
    (a b : F) (x : I → F)
    (hg : ∑ ω, (g ω).val x = a+b*u) (hh : ∑ ω, (h ω).val x = a+b*v) :
    ∑ ω, (extend u v i g h ω).val x = a+b*x i := by
  rw [← Equiv.sum_comp (Fin.consEquiv (n := d) (fun _ => Bool)),
    Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ ω, (extend u v i g h (Fin.cons true ω)).val x) +
    (∑ ω, (extend u v i g h (Fin.cons false ω)).val x) = _
  simp only [extend, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_true, ite_false,
    Form.val_insert, ← mul_sum, hg, hh]
  have h₁ := mul_inv (sub_ne_zero.mpr huv)
  have hn : (v-u)⁻¹ = -(u-v)⁻¹ := ZMod.inv_eq_of_mul_eq_one _ _ _ (by
    rw [show v-u = -(u-v) by ring, neg_mul_neg, h₁])
  rw [hn]
  calc
    _ = (a+b*x i)*((u-v)*(u-v)⁻¹) := by ring
    _ = _ := by rw [h₁, mul_one]

def decay : ℕ → ℝ → ℝ
  | 0, δ => δ
  | n+1, δ => decay n (thin δ)

theorem decay_bounds (d : ℕ) (hd : 0 < δ) (h₁ : δ ≤ 1) :
    0 < decay d δ ∧ decay d δ ≤ δ := by
  induction d generalizing δ with
  | zero => exact ⟨hd,le_rfl⟩
  | succ n ih =>
    have ht := thin_le hd h₁
    have h := ih (thin_pos hd) (ht.trans h₁)
    exact ⟨h.1,h.2.trans ht⟩

theorem interpolate (s : Finset I) (hd : 0 < δ) (h₁ : δ ≤ 1) (hD : Dense B D δ)
    (hm : ∀ i, 4 ≤ decay s.card δ * B.m i) :
    ∃ E : Domain I p, (∀ x, E x → D x) ∧ Dense B E (decay s.card δ) ∧
      ∀ f, Fits B D s f → ∃ g : Terms s.card → Form I p s.card,
        ∀ x ∈ B.points, E x → ∑ ω, (g ω).val x = f x := by
  induction s using Finset.induction_on generalizing δ D with
  | empty =>
    rw [card_empty]
    refine ⟨D,fun _ => id,hD,?_⟩
    intro f hf
    obtain ⟨z,hz⟩ := hD.pos hd
    refine ⟨fun _ => Form.const (f z),fun x _ hx => ?_⟩
    have he : f z = f x := hf.1 z (mem_filter.mp hz).2 x hx (by simp)
    simp [Form.const, he]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, decay] at hm ⊢
    have h₀ : 4 ≤ δ * B.m i := (hm i).trans (mul_le_mul_of_nonneg_right
      (((decay_bounds _ (thin_pos hd) ((thin_le hd h₁).trans h₁)).2).trans (thin_le hd h₁))
      (Nat.cast_nonneg _))
    obtain ⟨u,hu,v,hv,huv,hT⟩ := anchors hD hd i h₀
    obtain ⟨E,hE,he,hh⟩ := ih (thin_pos hd) ((thin_le hd h₁).trans h₁) hT hm
    refine ⟨E,fun x hx => (hE x hx).1,he,?_⟩
    intro f hf
    obtain ⟨g,hg⟩ := hh _ (hf.fix hi u (.inl rfl))
    obtain ⟨k,hk⟩ := hh _ (hf.fix hi v (.inr rfl))
    refine ⟨extend u v i g k,fun x hx hxe => ?_⟩
    have ht := hE x hxe
    obtain ⟨a,b,hab⟩ := hf.2 i (mem_insert_self _ _) x ht.1
    have hxi := hab (x i) ((B.mem_axis _ _).mpr (B.mem_points.mp hx i))
      (by simpa using ht.1)
    rw [update_eq_self] at hxi
    rw [hxi]
    exact extend_sum g k huv a b x ((hg x hx hxe).trans (hab u hu ht.2.1))
      ((hk x hx hxe).trans (hab v hv ht.2.2))

#print axioms interpolate

end Scales.Double.Records
