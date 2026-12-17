import DApproxInduct
import DApproxNum

/-! An ordinary progression partition for an arbitrary bounded
root-dependent loss, from the single-box spectral theorem. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

variable {C : ℕ} {R B M H : ℝ}

open Numerics
variable [Fact p.Prime] [Fintype A] {X ε : ℝ}

theorem Game.full (hs : Spectral C) (G : Game p n A Y) (u : Utility Y)
    (hx : 2 ≤ X) (hc : log (Fintype.card A) ≤ X^((n+2)^3))
    (hp : X^((n+2)^(C+16)) ≤ log p) :
    G.Result u p (log p / X^((n+2)^(C+16))) (1/X^((n+2)^3)) := by
  let s := scale C n hx
  have hp' := (size C n hx).trans hp
  have hR : (p:ℝ) ≤ ratio n X * p :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) s.ratio
  obtain ⟨a,ha,hh⟩ := Game.approximate hs s le_rfl hR hc hp' G u
  have hh' : 0 < height C n X := by linarith [s.height_big]
  have hs' : height C n X^(n+1) ≤ X^exponent C n := le_trans
    (le_mul_of_one_le_left (by positivity) (by linarith [s.size_big])) (size C n hx)
  have hn : 0 ≤ log p := le_trans (by positivity) hp
  exact ⟨a,ha.mono (div_le_div_of_nonneg_left hn (by positivity) hs'),hh⟩

theorem field_mean (f : F → ℝ) : (𝔼 x, f x) = 𝔼 x : Fin p, f (x.val:F) := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,ZMod.card,
    Fintype.card_fin,root_sum f le_rfl (fun z h => (h (ZMod.val_lt z)).elim)]

def decoded (P : Table p n A) (D : (Vertex n → A) → (Vertex n → A) → Y)
    (x : F) (h : Fin n → F) :=
  D (fun ω => P.phi ω (x + offset h ω)) (fun ω => P.psi ω (offset h ω))

theorem bounded_loss (hs : Spectral C) (P : Table p n A)
    (D : (Vertex n → A) → (Vertex n → A) → Y)
    (loss : F → Y → ℝ) (hl : ∀ x y, 0 ≤ loss x y ∧ loss x y ≤ 1)
    (hx : 2 ≤ X) (hc : log (Fintype.card A) ≤ X^((n+2)^3))
    (hp : X^((n+2)^(C+16)) ≤ log p) :
    ∃ a : Fin p → Y, Partitioned p (log p / X^((n+2)^(C+16))) a ∧
      (𝔼 x : Fin p, loss (x.val:F) (a x)) ≤
        (𝔼 x, 𝔼 h, loss x (decoded P D x h)) + 1/X^((n+2)^3) := by
  let G : Game p n A Y := ⟨P,D,fun _ => 1,fun _ => by norm_num⟩
  let u : Utility Y := ⟨fun x y => 1-loss (x:F) y,fun x y =>
    ⟨sub_nonneg.mpr (hl _ _).2,sub_le_self _ (hl _ _).1⟩⟩
  obtain ⟨a,ha,h⟩ := Game.full hs G u hx hc hp
  refine ⟨a,ha,?_⟩
  have he (x : Fin p) (b : Fin n → F) :
      (G.test u x.val).eval (x.val:F) b = 1-loss (x.val:F) (decoded P D (x.val:F) b) := by
    rw [Game.eval]
    change 1 * _ = _
    rw [one_mul]
    rfl
  have hm : G.mass = 1 := Fintype.expect_const _
  rw [hm,one_mul,Game.score,expect_comm] at h
  simp only [he,expect_sub_distrib,Fintype.expect_const,Utility.mean,u] at h
  rw [field_mean]
  linarith only [h]

#print axioms bounded_loss
end Scales.Double.Approx
