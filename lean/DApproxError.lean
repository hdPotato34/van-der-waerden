import DApproxPair

/-! The variation from each endpoint to the progression start costs
at most α per endpoint. Averaging the two approximation errors uses
the ratio between the prime and the length of the root interval. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

open Entropy Scales.Upper.Fourier
variable [Fact p.Prime] [Fintype A] (P : Table p (n+1) A) (y : Fin n → ZMod p)
variable {M α R : ℝ}

def error (M α : ℝ) (x : F) :=
  ∑ a, ∑ b, |P.rowLaw y a b x - P.rowPoly y M α a b x|

def phaseCost (M α : ℝ) (x z : F) :=
  ∑ a, ∑ b, |P.rowPoly y M α a b x - P.rowPoly y M α a b z|

theorem via_start (M α : ℝ) (x z b : F) :
    P.distance y x z ≤ error P y M α x + error P y M α z +
      (phaseCost P y M α x b + phaseCost P y M α z b) := by
  simp only [Table.distance,error,phaseCost,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  let q := P.rowPoly y M α i j
  have hx := abs_sub_le (P.rowLaw y i j x) (q x) (q b)
  have hz := abs_sub_le (P.rowLaw y i j z) (q z) (q b)
  have h := abs_sub_le (P.rowLaw y i j x) (q b) (P.rowLaw y i j z)
  rw [abs_sub_comm (q b) (P.rowLaw y i j z)] at h
  dsimp [q] at h hx hz
  linarith only [h,hx,hz]

theorem pair_distance [NeZero N] (C : Cover N v V) (hV : 0 < V) (hVW : V ≤ W)
    (hN : N ≤ p) (hp : (p:ℝ) ≤ R*N) (hM : 1 ≤ M) (hα : 0 < α) (hα' : α ≤ 1/4)
    (hc : log (Fintype.card (Vertex n → A)) ≤ M) (hW : 100 * exp M / α ≤ W)
    (harc : LocalAffine.Arc (spectrum (C := fun _ => A) P.moving P.right M α y)
      (1/(W:ℝ)^2) (v:F)) :
    pair C (fun x z => P.distance y (x.val:F) (z.val:F)) ≤ 2*R*α + 2*α := by
  let f (x : Fin N) := error P y M α (x.val:F)
  have he : (𝔼 x, f x) ≤ R*α := restrict_mean hN hp hα.le (error P y M α)
    (fun _ => by unfold error; positivity)
    (smooth_error (left (C := fun _ => A) P.moving y) (P.right y) hM hα hα' hc hc)
  have hm : ∑ a, ∑ b, ∑ r, ‖fourier (P.rowPoly y M α a b) r‖ ≤ exp M :=
    smooth_mass (left (C := fun _ => A) P.moving y) (P.right y) hM hα hα' hc hc
  have hw : 0 < (W:ℝ) := Nat.cast_pos.mpr (hV.trans_le hVW)
  have hq (i) (j : Fin (C.len i)) :
      phaseCost P y M α ((C.equiv ⟨i,j⟩).val:F) (C.start i:F) ≤ α := by
    rw [Cover.equiv_val,Nat.cast_add,Nat.cast_mul]
    have hj : j.val ≤ 2*W := by have := C.hi i; omega
    apply (sum_le_sum (fun a _ => sum_le_sum (fun b _ =>
      Table.row_poly_close (P.rowPoly y M α) hw harc hj (C.start i) a b))).trans
    simp only [← sum_mul]
    apply (mul_le_mul_of_nonneg_right hm (by positivity)).trans
    rw [← mul_div_assoc,div_le_iff₀ hw]
    linarith [(div_le_iff₀ hα).mp hW,exp_pos M]
  apply le_trans (b := pair C (fun x z => f x + f z + 2*α))
  · apply pair_mono
    intro i j k
    apply (via_start P y M α _ _ (C.start i)).trans
    rw [two_mul]
    exact add_le_add le_rfl (add_le_add (hq i j) (hq i k))
  rw [pair_add,pair_add,pair_left C hV f,pair_right C hV f,
    pair_left C hV (fun _ => 2*α),Fintype.expect_const]
  linarith

end Scales.Double.Approx
