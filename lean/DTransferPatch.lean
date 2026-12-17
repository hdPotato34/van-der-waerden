import DTransferState
import DTransferCube
import DEntReference

/-! A reference patch sampled by cyclic translations in its own side lengths. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Records Transport Transport.Walk Scales.Upper
open scoped Classical BigOperators

structure Patch (n p N U : ℕ) where
  Ω : Type
  fin : Fintype Ω
  ne : Nonempty Ω
  point : Index U n → Ω → Index N n
  offset : Ω → (Fin n → Bool) → Fin n → ZMod p
  hit : Index U n → Ω → Prop

attribute [instance] Patch.fin Patch.ne

variable {n p N U W : ℕ} {R : Type}

structure Patch.Valid (P : Patch n p N U) (f : Description n p R)
    (D : Finset (Index N n)) (e v W : ℕ) (β : ℝ) : Prop where
  mass : β ≤ 𝔼 ω, bit (P.hit 0 ω)
  law : ∀ (z : Index U n) (g : Index N n → ℝ),
    (𝔼 ω, bit (P.hit z ω)*g (P.point z ω)) = 𝔼 ω, bit (P.hit 0 ω)*g (P.point 0 ω)
  mem : ∀ z ω, P.hit z ω → P.point z ω ∈ D
  small : ∀ z ω, P.hit z ω → ∀ a ∈ f.nodes,
    Quiet ((v:ZMod p)*(e:ZMod p)*a.val (coords p (P.point z ω))) (1/(W:ℝ)^6)
  affine : ∀ z ω, ∃ u, ∀ i, coords p (P.point z ω) i =
    P.offset ω u i + (e:ZMod p)*coords p z i

def Patches (p n N U W : ℕ) [Fact p.Prime] [NeZero N] [NeZero U]
    (T R : Type) [Fintype T] [Nonempty T] (L δ : ℝ) (s v : ℕ) : Prop :=
  ∀ (f : T → Description n p R) (D : T → Finset (Index N n)),
    (∀ a, (f a).Valid v L s) → (∀ a, ∀ x ∈ D a, (f a).dom (coords p x)) →
    (∀ a, δ ≤ density (D a)) → N ≤ p → U ≤ W →
    n+8 ≤ W → 2^n ≤ W → 2*exp L ≤ (W:ℝ) → 0 < δ → δ ≤ 1 →
    4 ≤ retained n δ (n+1) * W → W^widthCost (Fintype.card T) ⌈L⌉₊ n ≤ N →
    ∃ e : ℕ, 1 ≤ e ∧ e*W ≤ N ∧ ∃ P : T → Patch n p N U,
      ∀ a, (P a).Valid (f a) (D a) e v W (retained n δ (n+1))

end Scales.Double.Transfer
