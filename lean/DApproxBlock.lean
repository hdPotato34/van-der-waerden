import DApproxPad

/-! Score and pure mask after padding the smaller table to its field. -/

noncomputable section
namespace Scales.Double.Approx
open Scales.Upper Scales.Upper.Blocks Scales.Upper.CubeDefs Scales.Double.Order Finset Real
open scoped BigOperators Classical

variable {p n N v V W q : ℕ} {A Y : Type}
local notation "F" => ZMod p

namespace Game

variable (G : Game p (n+1) A Y) (u : Utility Y) (o : Fin n → ZMod p)
  (v W q r : ℕ) (z t : ZMod p)

def contribution (y : Fin n → F) (x : ℕ) (z t : F) :=
  (G.test u x).frozen y (x:F) z t

def block [NeZero W] (m : ℕ) :=
  𝔼 i : Fin n → ZMod W, 𝔼 j : Fin m, G.contribution u (point o v i) (r+v*j.val) z t

def coeff [NeZero W] :=
  𝔼 i : Fin n → ZMod W, G.weight (Fin.cons t (point o v i))

theorem coeff_nonneg [NeZero W] : 0 ≤ G.coeff o v W t :=
  expect_nonneg fun _ _ => (G.unit _).1

variable [NeZero W] [NeZero q]

theorem child_score {m : ℕ} (hm : m ≤ W) (hq : (n+1)*W ≤ q) :
    (G.child o v W q r z t).score (u.sub r v) m =
      ((W:ℝ)/q)^n * G.block u o v W r z t m := by
  let f (h : Fin n → ZMod q) := 𝔼 j : Fin m,
    ((G.child o v W q r z t).test (u.sub r v) j.val).eval (j.val:ZMod q) h
  have hW : W ≤ q := by rw [Nat.add_mul,one_mul] at hq; omega
  have hsum : (∑ h, f h) = ∑ i : Fin n → ZMod W,
      𝔼 j : Fin m, G.contribution u (point o v i) (r+v*j.val) z t := by
    rw [box_sum f hW (fun h hh => by simp [f,child_out _ _ _ _ _ _ _ _ _ _ _ hh])]
    apply sum_congr rfl
    intro i _
    exact expect_congr rfl fun j _ => G.child_in u o v W q r z t _ (j.isLt.trans_le hm) i hq
  change (𝔼 h, f h) = _
  rw [block,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,hsum]
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,div_pow]
  have hwp : 0 < (W:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  field_simp

def one (Y : Type) : Utility Y := ⟨fun _ _ => 1,fun _ _ => by norm_num⟩

theorem one_score {n : ℕ} (H : Game q n A Y) :
    H.score (one Y) 1 = H.mass := by
  simp [score,mass,Table.eval,test,one,weight]

theorem child_mass (hq : (n+1)*W ≤ q) :
    (G.child o v W q r z t).mass = ((W:ℝ)/q)^n * G.coeff o v W t := by
  rw [← one_score]
  have he : one Y = (one Y).sub r v := rfl
  rw [he,child_score G _ _ _ _ _ _ _ _ (NeZero.pos W) hq]
  simp [block,coeff,contribution,Table.frozen,test,weight,one]

end Game
end Scales.Double.Approx
