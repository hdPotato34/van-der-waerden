import DGeneralClose
import DGeneralCost

/-! Simultaneous real-coordinate approximation for the scaled
real and imaginary parts. -/

noncomputable section
namespace Scales.Double.General
open Scales.Upper Scales.Upper.CubeDefs Finset Real
open scoped BigOperators Classical

variable {p s a R C : ℕ} {δ K ε X : ℝ}
local notation "F" => ZMod p

open Joint
variable [Fact p.Prime]

def height (C s R : ℕ) (K ε : ℝ) :=
  sizeBase s R K ε ^ ((s+2)^(C+19))

theorem parts (hbox : Order.Spectral C) (h : Setting s R K ε)
    (ha : (a:ℝ) = 2*R) (D : Fin a → F → ℂ) (b : Fin a → Bool)
    (ht : ∀ j, Test s K (D j))
    (hp : height C s R K ε ≤ log p) :
    ∃ f : Fin p → Fin a → ℝ,
      Approx.Ordinary p ((p:ℝ)^(1/height C s R K ε)) f ∧
      ∀ j, (𝔼 x : Fin p, |part (b j) (D j (x.val:F))/K - f x j|) ≤ 2*eta K ε := by
  have hrs : 1 ≤ (R:ℝ) := by exact_mod_cast h.count
  have ha' : 1 ≤ a := by exact_mod_cast (show (1:ℝ) ≤ a by linarith)
  let : Nonempty (Fin a) := ⟨⟨0,ha'⟩⟩
  choose g hg hv using fun j =>
    coordinate (ht j) h.scale h.order (mul_pos (by norm_num) h.eta_pos : 0 < 2*eta K ε) (b j)
  let δ := precision s K ε
  let M := sizeBase s R K ε ^ 16
  have hx := h.base_one
  have hd : 0 < δ := h.prec_pos
  have hm : 1 ≤ M := one_le_pow₀ hx
  obtain ⟨f,_,hpart,hf⟩ := Approx.common hbox (by have := h.order; omega : 1 ≤ s)
    ha' hm hd (by linarith [show δ ≤ 1/4 from h.prec_small])
    (encode (s:=s) g δ) direction (invariant g δ)
    (h.alphabet ha) (productTable s a δ) (table_unit s a hd) ((h.power C ha).trans hp)
  refine ⟨fun x j => recover s K ε (f x j),?_,fun j => ?_⟩
  · apply ordinary_map hpart _ (fun z j => recover s K ε (z j))
    have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast (NeZero.pos p)
    apply rpow_le_rpow_of_exponent_le hp₁
    exact one_div_le_one_div_of_le (by positivity) (h.power C ha)
  · apply error h hg j _ hf
    exact (hv j).trans_eq (by ring)

#print axioms parts
end Scales.Double.General
