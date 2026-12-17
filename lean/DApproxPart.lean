import DOrderPad
import Blocks

/-! Encoding a partition by the bijection between all progression indices
and the original interval. Parts may have different positive steps. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

def Partitioned (N : ℕ) (L : ℝ) (a : Fin N → Y) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (start stride len : I → ℕ),
    (∀ i, 0 < stride i) ∧ (∀ i, 0 < len i) ∧ (∀ i, L ≤ log (len i)) ∧
    ∃ e : (Σ i, Fin (len i)) ≃ Fin N,
      (∀ i j, (e ⟨i,j⟩).val = start i + stride i * j.val) ∧
      ∀ i j k, a (e ⟨i,j⟩) = a (e ⟨i,k⟩)

variable {L L' : ℝ}

theorem Partitioned.const (hn : 0 < N) (hl : L ≤ log N) (y : Y) :
    Partitioned N L (fun _ => y) := by
  let e : (Σ _ : Unit, Fin N) ≃ Fin N :=
    ⟨fun x => x.2,fun x => ⟨(),x⟩,fun _ => rfl,fun _ => rfl⟩
  exact ⟨Unit,inferInstance,fun _ => 0,fun _ => 1,fun _ => N,
    fun _ => Nat.zero_lt_one,fun _ => hn,fun _ => hl,e,by simp [e],fun _ _ _ => rfl⟩

theorem Partitioned.mono {a : Fin N → Y} (h : Partitioned N L a) (hl : L' ≤ L) :
    Partitioned N L' a := by
  obtain ⟨I,fin,r,d,m,hd,hm,hl',he⟩ := h
  exact ⟨I,fin,r,d,m,hd,hm,fun i => hl.trans (hl' i),he⟩

variable (C : Cover N v V)

def glue (a : ∀ i, Fin (C.len i) → Y) (x : Fin N) : Y :=
  a (C.equiv.symm x).1 (C.equiv.symm x).2

theorem glue_apply (a : ∀ i, Fin (C.len i) → Y) (i) (j : Fin (C.len i)) :
    glue C a (C.equiv ⟨i,j⟩) = a i j := by
  unfold glue
  rw [C.equiv.symm_apply_apply]

theorem partitioned_glue (hv : 0 < v) (a : ∀ i, Fin (C.len i) → Y)
    (ha : ∀ i, Partitioned (C.len i) L (a i)) : Partitioned N L (glue C a) := by
  unfold Partitioned at ha
  choose I fin r d m hd hm hl e he hc using ha
  let J := Σ i, I i
  let e' := ((Equiv.sigmaAssoc (fun i j => Fin (m i j))).trans
    (Equiv.sigmaCongrRight e)).trans C.equiv
  let f (x : J) := C.start x.1 + v * r x.1 x.2
  let s (x : J) := v*d x.1 x.2
  let t (x : J) := m x.1 x.2
  let inst (i) : Fintype (I i) := fin i
  refine ⟨J,inferInstance,f,s,t,fun x => Nat.mul_pos hv (hd _ _),fun x => hm _ _,
    fun x => hl _ _,e',?_,?_⟩
  · rintro ⟨i,j⟩ k
    change (C.equiv ⟨i,e i ⟨j,k⟩⟩).val = C.start i + v*r i j + v*d i j*k.val
    rw [Cover.equiv_val,he,mul_add,← mul_assoc,← add_assoc]
  · rintro ⟨i,j⟩ k l
    change glue C a (C.equiv ⟨i,e i ⟨j,k⟩⟩) = glue C a (C.equiv ⟨i,e i ⟨j,l⟩⟩)
    rw [glue_apply,glue_apply,hc]

def combine (f : Fin C.N → ℝ) := 𝔼 x : Fin N, f (C.equiv.symm x).1

theorem combine_eq (f : Fin N → ℝ) :
    (𝔼 x, f x) = combine C (fun i => 𝔼 j, f (C.equiv ⟨i,j⟩)) := by
  unfold combine
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    ← Equiv.sum_comp C.equiv f,← Equiv.sum_comp C.equiv (fun x => _)]
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  congr 1
  apply sum_congr rfl
  intro i _
  let g := fun i => 𝔼 j, f (C.equiv ⟨i,j⟩)
  have hh (j : Fin (C.len i)) : g (C.equiv.symm (C.equiv ⟨i,j⟩)).1 = g i := by
    rw [C.equiv.symm_apply_apply]
  apply Eq.trans _ (sum_congr rfl (fun j _ => (hh j).symm))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold g
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  by_cases h : C.len i = 0
  · have he : IsEmpty (Fin (C.len i)) := by rw [h]; infer_instance
    simp
  field_simp

end Scales.Double.Approx
