import LCNormalize

/-! An encoding may be followed by an independently chosen encoding
on each of its nonempty fibres. -/
noncomputable section
namespace Scales.Convolution.Carry
open Finset
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {b : I → ℕ}

open Pinning
variable {X Y Z : Type} {c d : ℕ}

theorem by_fibre {f : X → Y} {g : X → Z}
    (h : Coded f c)
    (h' : ∀ x : X, Coded (fun y : {y // f y = f x} => g y.val) d) :
    Coded g (c*d) := by
  have hD (z : Y) : Coded (fun y : {y // f y = z} => g y.val) d := by
    by_cases he : ∃ x, f x = z
    · obtain ⟨x,rfl⟩ := he
      exact h' x
    · exact ⟨fun x => (he ⟨x.val,x.property⟩).elim,
        fun x _ _ => (he ⟨x.val,x.property⟩).elim⟩
  unfold Coded at hD
  choose v hv using hD
  let F := fun x => v (f x) ⟨x,rfl⟩
  have he (x : X) (z : Y) (e : f x = z) : F x = v z ⟨x,e⟩ := by subst z;rfl
  have hc : Coded F d := ⟨F,fun _ _ e => e⟩
  refine (h.pair hc).determines fun x y e => ?_
  have ef : f x = f y := congrArg Prod.fst e
  have eq : F x = F y := congrArg Prod.snd e
  exact hv (f y) ⟨x,ef⟩ ⟨y,rfl⟩ ((he x _ ef).symm.trans eq)

theorem recover {U : ℕ} (hu : 0 < U) {x y : ℝ}
    (h : ⌊(U:ℝ)*x⌋ = ⌊(U:ℝ)*y⌋) :
    ⌊x⌋ = ⌊y⌋ ∧ ⌊(U:ℝ)*Int.fract x⌋ = ⌊(U:ℝ)*Int.fract y⌋ := by
  have hl (z : ℝ) : ⌊(U:ℝ)*z⌋ / (U:ℤ) = ⌊z⌋ := by
    rw [← Int.floor_div_natCast, mul_div_cancel_left₀ _ (by exact_mod_cast hu.ne')]
  have he : ⌊x⌋ = ⌊y⌋ := by rw [← hl x,← hl y,h]
  refine ⟨he,?_⟩
  unfold Int.fract
  rw [mul_sub,mul_sub,← Int.cast_natCast,← Int.cast_mul,← Int.cast_mul,
    Int.floor_sub_intCast,Int.floor_sub_intCast,Int.cast_natCast,h,he]

variable {P : Basis I G k} {M B H : ℕ}

def observe (P : Basis I G k) (B H : ℕ) (L : Slot b → G → ℝ) (ji : Fin k × G) : ℤ :=
  ⌊((B^H:ℕ):ℝ)*raw P b L ji.1 ji.2⌋

theorem read_carry (hB : 0 < B) {L L' : Slot b → G → ℝ}
    (h : observe P B H L = observe P B H L') : carry P b L = carry P b L' := by
  funext j x
  exact congrArg Neg.neg (recover (pow_pos hB H) (congrFun h (j,x))).1

theorem read_record (hB : 0 < B) {L L' : Slot b → G → ℝ}
    (h : observe P B H L = observe P B H L')
    (j : Fin k) (x : G) :
    ⌊(B:ℝ)^H*Int.fract (raw P b L j x)⌋ =
    ⌊(B:ℝ)^H*Int.fract (raw P b L' j x)⌋ := by
  rw [← Nat.cast_pow]
  exact (recover (pow_pos hB H) (congrFun h (j,x))).2


end Scales.Convolution.Carry
