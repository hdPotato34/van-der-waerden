import LCTree
import LRInterval

/-! The count applied to the radix orbit. -/
noncomputable section
namespace Scales.Convolution.Num
open Pinning Carry Hankel
open scoped Classical

abbrev Label (u t : ℕ) := Path (Edge (n u) (T u)) t → Ambient (n u) (D u t) → ℤ

def label (u t p : ℕ) (a : ℤ) : Label u t :=
  radixLabel (n u) (D u t) (b u t) (B u t) (H u t) t (T u) p a

theorem ambient_card (u t : ℕ) : Fintype.card (Ambient (n u) (D u t)) = m u t := by
  simp [Ambient,m,ZMod.card]

theorem edge_card (u : ℕ) : Fintype.card (Edge (n u) (T u)) = w u := by
  simp [Edge,w,mul_assoc]

theorem template {X : Type} {k : ℕ} (u t p : ℕ) (hk : 2 ≤ k) (e : Fin k → ℤ)
    (he : ∀ j, |e j| ≤ (k:ℤ)) (x : X → Fin k → ℤ)
    (ha : ∀ a, ∃ b c f : ℝ, ∀ j, (x a j:ℝ) = b + c*j.val + f*(e j:ℝ)) :
    Coded (fun a j => label u t p (x a j))
      (cost k (m u t) (B u t) (H u t) (w u) t) := by
  let T' := treeKernel (n u) (D u t) (b u t) (B u t) (T u)
  let y := fun a j => radixPoint (n u) (D u t) (b u t) (Q u t) p (x a j)
  rw [← ambient_card, ← edge_card]
  refine all_coded hk (B_pos u t) (H u t) t e he y ?_ T'
  intro a
  obtain ⟨b₀,c,f,h⟩ := ha a
  let g : Ambient (n u) (D u t) → ℝ := radixFreq (b u t) (Q u t) p
  have ey : y a = fun j i =>
      Int.fract (g i*b₀ + (g i*c)*j.val + (g i*f)*(e j:ℝ)) := by
    funext j i
    change Int.fract (g i * (x a j:ℝ)) = _
    rw [h,mul_add,mul_add,← mul_assoc,← mul_assoc]
  rw [ey]
  exact root_rep e (fun i => g i*b₀) (fun i => g i*c) (fun i => g i*f)

theorem radix_coded (u t k p : ℕ) (hk : 2 ≤ k) (_hu : 65536 ≤ u) (_ht : t ≤ 2*u^4) :
    CodedRadix u t k p := by
  refine template u t p hk (fun _ => 0) (by simp)
    (fun a : ℕ × ℕ => fun i : Fin k => (a.1+i.val*a.2 : ℕ)) ?_
  intro a
  refine ⟨a.1,a.2,0,fun j => ?_⟩
  simp [mul_comm]

theorem all_radix_coded : AllRadixCoded := radix_coded

#print axioms all_radix_coded
end Scales.Convolution.Num
