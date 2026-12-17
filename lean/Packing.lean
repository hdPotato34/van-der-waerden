import VectorReturn
import Mathlib.Tactic.Choose

/-! Packing frequencies without a lattice basis. A common change of
scale makes all previously retained frequencies small as real numbers.
A new separated frequency then gives disjoint integer translates. -/

noncomputable section
namespace Scales.Upper.Return
open Finset

variable {t : ℕ}

private lemma literal {x δ : ℝ} (h : near x δ) (hx : |x| ≤ 1/4) : |x| ≤ δ := by
  by_contra! hn
  obtain ⟨a,ha⟩ := h
  have hb := abs_le.mp ha
  have hc := abs_le.mp hx
  have hu : (-1 : ℝ) < a := by linarith
  have hv : (a : ℝ) < 1 := by linarith
  have hu' : (-1 : ℤ) < a := by exact_mod_cast hu
  have hv' : a < (1:ℤ) := by exact_mod_cast hv
  have : a = 0 := by omega
  simp [this] at ha
  exact hn.not_ge ha

lemma scale_back {β : Fin t → ℝ} {j : ℕ} {z : Fin t → ℤ} {y : Fin t → ℝ}
    (h : ∀ i, y i = (j:ℝ) * β i - z i) (a : Fin t → ℤ) :
    dot a y = (j:ℝ) * dot a β - ((∑ i, a i * z i : ℤ):ℝ) := by
  unfold dot
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [h i]; ring

lemma flatten {B : ℕ} (ht : 1 ≤ t) (hb : 1 ≤ B) (β : Fin t → ℝ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ (4*t*B)^t ∧ ∃ (z : Fin t → ℤ) (y : Fin t → ℝ),
      (∀ i, y i = (j:ℝ) * β i - z i) ∧
      ∀ a, small B a → ∀ ε : ℝ, near (dot a β) ε → |dot a y| ≤ (j:ℝ) * ε := by
  obtain ⟨j,hj,hj',hne⟩ := linear (L:=4*t*B) (by positivity) β
  unfold near at hne
  choose z hz using hne
  let y (i : Fin t) := (j:ℝ) * β i - z i
  have hy (i) : y i = (j:ℝ) * β i - z i := rfl
  refine ⟨j,hj,hj',z,y,hy,fun a ha ε he => literal ?_ ?_⟩
  · obtain ⟨m,hm⟩ := he.mul j
    refine ⟨m - ∑ i, a i * z i, ?_⟩
    rw [scale_back hy a, Int.cast_sub, sub_sub_sub_cancel_right]
    exact hm
  · calc
      |dot a y| ≤ ∑ i, |(a i:ℝ) * y i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin t, (B:ℝ) * (1 / ((4*t*B:ℕ):ℝ)) := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (by exact_mod_cast ha i) (hz i) (abs_nonneg _) (by positivity)
      _ ≤ 1/4 := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        apply le_of_eq
        field_simp

def shift (a b : Fin t → ℤ) (n : ℕ) (i : Fin t) := b i + (n:ℤ) * a i

lemma dot_shift (a b : Fin t → ℤ) (n : ℕ) (y : Fin t → ℝ) :
    dot (shift a b n) y = dot b y + (n:ℝ) * dot a y := by
  unfold dot shift
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by push_cast; ring

lemma small.shift {a b : Fin t → ℤ} {B C n Q : ℕ}
    (ha : small B a) (hb : small C b) (hn : n ≤ Q) :
    small (C+Q*B) (Return.shift a b n) := by
  intro i
  unfold Return.shift
  push_cast
  refine (abs_add_le _ _).trans (add_le_add (hb i) ?_)
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_mul (by exact_mod_cast hn) (ha i) (abs_nonneg _) (by positivity)

lemma disjoint {ι : Type} {Q : ℕ} {u : ι → Fin t → ℤ} (hu : Function.Injective u)
    {y : Fin t → ℝ} {δ : ℝ} (hold : ∀ x, |dot (u x) y| ≤ δ)
    {a : Fin t → ℤ} (hnew : 2*δ < |dot a y|) :
    Function.Injective (fun w : ι × Fin Q => shift a (u w.1) w.2.val) := by
  rintro ⟨x,i⟩ ⟨z,j⟩ he
  change shift a (u x) i.val = shift a (u z) j.val at he
  have hij : i = j := by
    by_contra h
    have hn : 1 ≤ |(i.val : ℝ) - j.val| := by
      have hh : 1 ≤ |(i.val : ℤ) - j.val| := by rw [abs_eq_max_neg]; omega
      exact_mod_cast hh
    have hd := congrArg (fun b => dot b y) he
    simp only [dot_shift] at hd
    apply (lt_irrefl (2*δ))
    calc
      2*δ < |dot a y| := hnew
      _ ≤ |(i.val : ℝ)-j.val| * |dot a y| := le_mul_of_one_le_left (abs_nonneg _) hn
      _ = |dot (u z) y - dot (u x) y| := by
        rw [← abs_mul, sub_mul, show (i.val : ℝ) * dot a y - j.val * dot a y =
          dot (u z) y - dot (u x) y by linarith]
      _ ≤ 2*δ := (abs_sub _ _).trans (by linarith [hold x,hold z])
  subst j
  congr 1
  apply hu
  funext l
  exact add_right_cancel (congrFun he l)

#print axioms flatten
#print axioms disjoint
end Scales.Upper.Return
