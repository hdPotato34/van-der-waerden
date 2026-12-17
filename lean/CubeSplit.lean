import CubeDefs

/-!
# Separating two directions of a mixed dual cube

List the two distinguished directions first. The 00 face omits the base
vertex. Each remaining face includes all its vertices. Conjugating the
11 product in the definition of C gives the order-two Fourier convention.
-/

noncomputable section
namespace Scales.Upper.CubeSplit
open Finset CubeDefs
open scoped BigOperators ComplexConjugate

variable {F : Type} [AddCommMonoid F] {n : ℕ}

def full (f : (Fin n → Bool) → F → ℂ) (h : Fin n → F) (y : F) :=
  ∏ ω, f ω (y + offset h ω)

def slice (f : (Fin (n+1) → Bool) → F → ℂ) (b : Bool) (ω : Fin n → Bool) :=
  f (Fin.cons b ω)

def face (f : (Fin (n+2) → Bool) → F → ℂ) (b c : Bool) :=
  slice (slice f b) c

variable (f : (Fin (n+2) → Bool) → F → ℂ)

def A (h : Fin n → F) (y : F) := full (face f true false) h y

def B (h : Fin n → F) (y : F) := full (face f false true) h y

def C (h : Fin n → F) (y : F) := conj (full (face f true true) h y)

theorem full_succ (g : (Fin (n+1) → Bool) → F → ℂ) (a : F) (h : Fin n → F) (x : F) :
    full g (Fin.cons a h) x = full (slice g false) h x * full (slice g true) h (x+a) := by
  let e := Fin.consEquiv (n := n) (fun _ => Bool)
  unfold full
  rw [← Equiv.prod_comp e, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  change (∏ ω : Fin n → Bool, g (Fin.cons false ω)
      (x + offset (Fin.cons a h) (Fin.cons false ω))) *
    (∏ ω : Fin n → Bool, g (Fin.cons true ω)
      (x + offset (Fin.cons a h) (Fin.cons true ω))) = _
  simp [slice, offset_cons, add_assoc]

theorem kernel_succ (g : (Fin (n+1) → Bool) → F → ℂ) (a : F) (h : Fin n → F) (x : F) :
    kernel g (Fin.cons a h) x =
      kernel (slice g false) h x * full (slice g true) h (x+a) := by
  unfold kernel full
  rw [split_prod, prod_mul_distrib, ← mul_prod_erase univ
    (fun ω => slice g true ω (x + a + offset h ω)) (mem_univ (fun _ => false))]
  simp [slice, offset_cons, add_assoc, mul_left_comm]

theorem kernel_split (u v : F) (h : Fin n → F) (x : F) :
    kernel f (Fin.cons u (Fin.cons v h)) x =
      kernel (face f false false) h x *
        (A f h (x+u) * B f h (x+v) * conj (C f h (x+u+v))) := by
  rw [kernel_succ, kernel_succ, full_succ]
  simp only [A, B, C, face, starRingEnd_self_apply]
  ring

private lemma bound_prod {g : (Fin n → Bool) → F → ℂ}
    (hg : ∀ ω x, ‖g ω x‖ ≤ 1) (h : Fin n → F) (y : F) (S : Finset (Fin n → Bool)) :
    ‖∏ ω ∈ S, g ω (y + offset h ω)‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun ω _ => hg ω _)

theorem bound_kernel {g : (Fin n → Bool) → F → ℂ}
    (hg : ∀ ω x, ‖g ω x‖ ≤ 1) (h : Fin n → F) (y : F) :
    ‖kernel g h y‖ ≤ 1 := bound_prod hg h y _

variable {f} (hf : ∀ ω x, ‖f ω x‖ ≤ 1)

include hf

omit [AddCommMonoid F] in
theorem bound_face (b c : Bool) (ω : Fin n → Bool) (x : F) :
    ‖face f b c ω x‖ ≤ 1 := hf _ x

theorem bound_A (h : Fin n → F) (y : F) : ‖A f h y‖ ≤ 1 :=
  bound_prod (bound_face hf true false) h y _

theorem bound_B (h : Fin n → F) (y : F) : ‖B f h y‖ ≤ 1 :=
  bound_prod (bound_face hf false true) h y _

theorem bound_C (h : Fin n → F) (y : F) : ‖C f h y‖ ≤ 1 := by
  rw [C, RCLike.norm_conj]
  exact bound_prod (bound_face hf true true) h y _

omit hf
variable (f) [Fintype F]
omit [AddCommMonoid F] in
private lemma expect_cons (φ : (Fin (n+1) → F) → ℂ) :
    (𝔼 a, φ a) = 𝔼 h : Fin n → F, 𝔼 b : F, φ (Fin.cons b h) := by
  rw [expect_comm, ← expect_product', univ_product_univ]
  symm
  exact Fintype.expect_equiv (Fin.consEquiv (n := n) (fun _ => F)) _ _ fun _ => rfl

theorem disintegration (x : F) :
    mixed f x = 𝔼 h : Fin n → F, kernel (face f false false) h x *
      (𝔼 u, 𝔼 v, A f h (x+u) * B f h (x+v) * conj (C f h (x+u+v))) := by
  unfold mixed
  rw [expect_cons, expect_cons]
  apply expect_congr rfl
  intro h _
  rw [expect_comm]
  simp only [kernel_split, mul_expect]

variable {f}
include hf

theorem bound_inner (h : Fin n → F) (x : F) :
    ‖𝔼 u, 𝔼 v, A f h (x+u) * B f h (x+v) * conj (C f h (x+u+v))‖ ≤ 1 := by
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply expect_le univ_nonempty
  intro u _
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply expect_le univ_nonempty
  intro v _
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  apply (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (bound_C hf _ _)).trans
  exact (mul_le_of_le_one_right (norm_nonneg _) (bound_B hf _ _)).trans (bound_A hf _ _)

theorem bound_integrand (h : Fin n → F) (x : F) :
    ‖kernel (face f false false) h x *
      (𝔼 u, 𝔼 v, A f h (x+u) * B f h (x+v) * conj (C f h (x+u+v)))‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (bound_inner hf _ _)).trans
    (bound_kernel (bound_face hf false false) _ _)

#print axioms disintegration
#print axioms bound_integrand

end Scales.Upper.CubeSplit
