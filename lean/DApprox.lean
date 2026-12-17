import DApproxLoss
import DVector
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Common ordinary progression partitions for vector-valued completion
functions, conditional solely on the one-box spectral input. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

variable {C a s : ℕ} {M ε H : ℝ}

theorem Partitioned.map {Z : Type} {f : Fin N → Y} {L : ℝ}
    (h : Partitioned N L f) (g : Y → Z) : Partitioned N L (fun x => g (f x)) := by
  obtain ⟨I,fin,r,d,m,hd,hm,hl,e,he,hc⟩ := h
  exact ⟨I,fin,r,d,m,hd,hm,hl,e,he,fun i j k => congrArg g (hc i j k)⟩

/-- An equivalence records disjointness and coverage of all points.
The step is positive and the lengths meet the given real lower bound. -/
def Ordinary (p : ℕ) (lower : ℝ) (f : Fin p → Y) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (start step len : I → ℕ),
    (∀ i, 0 < step i) ∧ (∀ i, lower ≤ (len i:ℝ)) ∧
    ∃ e : (Σ i, Fin (len i)) ≃ Fin p,
      (∀ i j, (e ⟨i,j⟩).val = start i + step i * j.val) ∧
      ∀ i j k, f (e ⟨i,j⟩) = f (e ⟨i,k⟩)

theorem Partitioned.ordinary [NeZero p] {f : Fin p → Y}
    (h : Partitioned p (log p/H) f) : Ordinary p ((p:ℝ)^(1/H)) f := by
  obtain ⟨I,fin,r,d,m,hd,hm,hl,e,he,hc⟩ := h
  refine ⟨I,fin,r,d,m,hd,fun i => ?_,e,he,hc⟩
  rw [rpow_def_of_pos (Nat.cast_pos.mpr (NeZero.pos _)),mul_one_div]
  exact (le_log_iff_exp_le (Nat.cast_pos.mpr (hm i))).mp (hl i)

open VectorGrid
variable [Fact p.Prime] {U : Type} [AddCommGroup U] [Fintype U]
  {B : Fin s → Type} [∀ i, Fintype (B i)]

theorem common (hbox : Spectral C) (hs : 1 ≤ s) (ha : 1 ≤ a)
    (hm : 1 ≤ M) (he : 0 < ε) (he' : ε ≤ 1/2)
    (Y : ∀ i, F → U → B i) (v : Fin s → F → U)
    (hy : ∀ i x u z, Y i (x+z) (u+v i z) = Y i x u)
    (hb : ∑ i, log (Fintype.card (B i)) ≤ M)
    (T : (∀ i, B i) → Fin a → ℝ) (hT : ∀ w j, 0 ≤ T w j ∧ T w j ≤ 1)
    (hp : ((2+M+a)/ε)^((s+2)^(C+16)) ≤ log p) :
    ∃ f : Fin p → Fin a → ℝ, (∀ x j, 0 ≤ f x j ∧ f x j ≤ 1) ∧
      Ordinary p ((p:ℝ)^(1 / ((2+M+a)/ε)^((s+2)^(C+16)))) f ∧
      (𝔼 x : Fin p, ‖target Y T (x.val:F) - f x‖) ≤ ε := by
  obtain ⟨A,fin,P,D,hc,hd,havg⟩ := VectorGrid.table hs ha hm he he' Y v hy hb T hT
  let : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  let Z := {z : Fin a → ℝ // ∀ j, 0 ≤ z j ∧ z j ≤ 1}
  let out := fun b c => (⟨D b c,hd b c⟩ : Z)
  let loss := fun (x : F) (z : Z) => ‖target Y T x - z.val‖
  have hl (x : F) (z : Z) : 0 ≤ loss x z ∧ loss x z ≤ 1 := by
    refine ⟨norm_nonneg _,?_⟩
    unfold loss
    rw [pi_norm_le_iff_of_nonempty]
    intro j
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    obtain ⟨h₁,h₂⟩ := target_bounds Y T hT x j
    obtain ⟨h₃,h₄⟩ := z.property j
    constructor <;> linarith
  let X := (2+M+a)/ε
  have hx : 2 ≤ X := (le_div_iff₀ he).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) a])
  obtain ⟨f,hf,hf'⟩ := bounded_loss hbox P out loss hl hx hc hp
  refine ⟨fun x => (f x).val,fun x => (f x).property,
    (hf.map (fun z : Z => z.val)).ordinary,hf'.trans ?_⟩
  have he₁ : 1/X^((s+2)^3) ≤ ε/2 := by
    apply le_trans (one_div_le_one_div_of_le (by linarith : 0 < X)
      (le_self_pow₀ (by linarith) (by positivity)))
    rw [div_le_iff₀ (by linarith : 0 < X)]
    unfold X
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) a]
  exact (add_le_add havg he₁).trans_eq (by ring)

#print axioms common
end Scales.Double.Approx
