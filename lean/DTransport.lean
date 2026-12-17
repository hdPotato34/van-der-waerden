import DTransportPath
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
The translated records in uniform-propagation §3. The displacement list is
determined solely by the proposals. A record specifies one such displacement
and one bounded integer matrix for the entire vector of seed functions.
-/

noncomputable section
namespace Scales.Double.Transport
open Finset
open scoped Classical

variable {X I : Type} [AddCommGroup X] [Fintype I] {J B : ℕ}

/-- Each physical proposal allows a hold and the two forward, wrapped or
unwrapped displacements. Positions in X use ordinary addition. -/
def offsets (d : ℕ → Fin 3 → X) : ℕ → Finset X
  | 0 => {0}
  | t+1 => ((offsets d t) ×ˢ univ).image fun q => q.1 - d t q.2

theorem card_offsets (d : ℕ → Fin 3 → X) (J : ℕ) : (offsets d J).card ≤ 3^J := by
  induction J with
  | zero => simp [offsets]
  | succ t ih =>
    rw [offsets]
    apply card_image_le.trans
    rw [card_product, card_univ, Fintype.card_fin, pow_succ]
    exact Nat.mul_le_mul_right 3 ih

theorem mem_offsets {d : ℕ → Fin 3 → X} {x : ℕ → X}
    (h : ∀ t < J, ∃ i, x (t+1) = x t + d t i) :
    x 0 - x J ∈ offsets d J := by
  induction J with
  | zero => simp [offsets]
  | succ t ih =>
    obtain ⟨i,hi⟩ := h t (Nat.lt_succ_self _)
    refine mem_image.mpr ⟨(x 0 - x t,i), mem_product.mpr
      ⟨ih fun s hs => h s (Nat.lt_succ_of_lt hs), mem_univ _⟩, ?_⟩
    exact (sub_sub _ _ _).trans (congrArg (x 0 - ·) hi.symm)

def matrices (I : Type) [Fintype I] (D : ℕ) : Finset (I → I → ℤ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => Icc (-(D:ℤ)) D

theorem card_matrices (I : Type) [Fintype I] (D : ℕ) :
    (matrices I D).card = (2*D+1)^(Fintype.card I ^ 2) := by
  have h : (Icc (-(D:ℤ)) D).card = 2*D+1 := by rw [Int.card_Icc]; omega
  simp only [matrices, Fintype.card_piFinset, h, prod_const, card_univ, ← pow_mul, sq]

theorem Rows.mem_matrices {D : ℕ} {P : I → I → ℤ} (h : Rows P D) :
    P ∈ matrices I D := by
  simp only [matrices, Fintype.mem_piFinset, mem_Icc, ← abs_le]
  intro i j
  have h' : |(P i j : ℝ)| ≤ D :=
    (single_le_sum (f := fun k => |(P i k : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans (h i)
  exact_mod_cast h'

/-- A universal list: it can be fixed before the paths, auxiliary menus,
coefficients, errors or seed functions have been selected. -/
def records (I : Type) [Fintype I] (d : ℕ → Fin 3 → X) (J B : ℕ) :=
  offsets d J ×ˢ matrices I (B^J)

theorem card_records (I : Type) [Fintype I] (d : ℕ → Fin 3 → X) (J B : ℕ) :
    (records I d J B).card ≤ 3^J * (2*B^J+1)^(Fintype.card I ^ 2) := by
  rw [records,card_product,card_matrices]
  exact Nat.mul_le_mul_right _ (card_offsets d J)

/-- A path from the selected seed class yields one translated record.
All components share its argument. Auxiliary terms are evaluated only at
the terminal vertex and are independent of the record count. -/
theorem translated {p : ℕ} {Aux : ℕ → Type} [∀ t, Fintype (Aux t)]
    {K F : X → I → ZMod p} {U : ∀ t, X → Aux t → ZMod p} {C : I → Aux 0 → ℤ}
    {err : I → ZMod p} {v : ZMod p} {a δ : ℝ}
    {d : ℕ → Fin 3 → X} {x : ℕ → X}
    (hB : 1 ≤ B) (ha : 1 ≤ a) (hδ : 0 ≤ δ)
    (hC : Rows C a) (hK : K (x 0) = F (x 0) + mv C (U 0 (x 0)) + err)
    (he : ∀ i, Small v (err i) δ)
    (hd : ∀ t < J, ∃ i, x (t+1) = x t + d t i)
    (moves : ∀ t < J, Step B (K (x t)) (U t (x t))
      (K (x (t+1))) (U (t+1) (x (t+1)))) :
    ∃ r ∈ records I d J B, ∃ (C' : I → Aux J → ℤ) (e' : I → ZMod p),
      x J + r.1 = x 0 ∧ Rows r.2 ((B:ℝ)^J) ∧ Rows C' (a*(3*(B:ℝ)^2)^J) ∧
      (∀ i, Small v (e' i) ((B:ℝ)^J*δ)) ∧
      K (x J) = mv r.2 (F (x J + r.1)) + mv C' (U J (x J)) + e' := by
  obtain ⟨P,C',e',hP,hC',he',hr⟩ := terminal (B := (B:ℝ))
    (K := fun t => K (x t)) (U := fun t => U t (x t))
    (by exact_mod_cast hB) ha hδ hC hK he moves
  have hP' : Rows P (↑(B^J) : ℝ) := by rwa [Nat.cast_pow]
  have hx : x J + (x 0 - x J) = x 0 := add_sub_cancel _ _
  refine ⟨(x 0 - x J,P), mem_product.mpr ⟨mem_offsets hd,hP'.mem_matrices⟩,
    C', e', hx, hP, hC', he', ?_⟩
  simpa only [hx] using hr

#print axioms card_records
#print axioms translated

end Scales.Double.Transport
