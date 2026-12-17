import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Polynomial encodings of the words of floors. Project out one scalar
at a time. Both weak and strict cuts are retained, including tied values. -/
namespace Pinning

open Finset
open scoped Classical

/-- An encoding distinguishes unequal outputs, with no size restriction
on the input or output type. -/
def Coded {X Y : Type*} (out : X → Y) (n : ℕ) : Prop :=
  ∃ code : X → Fin n, ∀ x y, code x = code y → out x = out y

namespace Coded
variable {X Y Z C : Type*} {n m : ℕ} {out : X → Y}

theorem of_code [Fintype C] (c : X → C)
    (h : ∀ x y, c x = c y → out x = out y) :
    Coded out (Fintype.card C) :=
  ⟨fun x => Fintype.equivFin C (c x),
    fun x y hxy => h x y ((Fintype.equivFin C).injective hxy)⟩

theorem mono (h : Coded out n) (hn : n ≤ m) : Coded out m := by
  obtain ⟨c,hc⟩ := h
  exact ⟨fun x => (c x).castLE hn, fun x y he => hc x y (Fin.ext (congrArg (Fin.val (n := m)) he))⟩

theorem determines (h : Coded out n) {g : X → Z}
    (hg : ∀ x y, out x = out y → g x = g y) : Coded g n := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c, fun x y he => hg x y (hc x y he)⟩

theorem pair (h : Coded out n) {g : X → Z} (hg : Coded g m) :
    Coded (fun x => (out x, g x)) (n * m) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := hg
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    (of_code (out := fun x => (out x, g x)) (fun x => (c x, d x))
      (fun x y he => Prod.ext (hc x y (congrArg Prod.fst he)) (hd x y (congrArg Prod.snd he))))

theorem pi {ι : Type*} [Fintype ι] {f : X → ι → Y}
    (h : ∀ i, Coded (fun x => f x i) n) : Coded f (n ^ Fintype.card ι) := by
  unfold Coded at h
  choose c hc using h
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    (of_code (out := f) (fun x i => c i x)
      (fun x y he => funext fun i => hc i x y (congrFun he i)))

theorem card [Fintype X] [DecidableEq Y] (h : Coded out n) :
    (univ.image out).card ≤ n := by
  obtain ⟨c,hc⟩ := h
  have hr (y : univ.image out) : ∃ x, out x = y.val := by
    obtain ⟨x,_,hx⟩ := mem_image.mp y.property
    exact ⟨x,hx⟩
  choose r hr using hr
  have hi : Function.Injective (fun y => c (r y)) := by
    intro y z he
    exact Subtype.ext ((hr _).symm.trans ((hc _ _ he).trans (hr _)))
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective _ hi

end Coded

namespace Arrangement
variable {ι X : Type*}

def cost : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, m => cost n ((m+1)*(m+1)) * ((m+1)*(m+1))

def cuts (f : ι → ℚ) (a : ℚ) : (ι → Prop) × (ι → Prop) :=
  (fun i => f i ≤ a, fun i => f i < a)

private theorem equal_on_initial [Fintype ι] (P Q : ι → Prop)
    (hl : ∀ i j, P i → Q j → P j ∨ Q i)
    (hc : (univ.filter P).card = (univ.filter Q).card) : P = Q := by
  have he : univ.filter P = univ.filter Q := by
    by_cases hs : univ.filter P ⊆ univ.filter Q
    · exact eq_of_subset_of_card_le hs hc.ge
    · obtain ⟨i,hi,hni⟩ := not_subset.mp hs
      simp only [mem_filter,mem_univ,true_and] at hi hni
      refine (eq_of_subset_of_card_le ?_ hc.le).symm
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (hl i j hi (mem_filter.mp hj).2).resolve_right hni⟩
  funext i
  exact propext (by simpa using (show i ∈ univ.filter P ↔ i ∈ univ.filter Q by rw [he]))

noncomputable def counts [Fintype ι] (f : ι → ℚ) (a : ℚ) :
    Fin (Fintype.card ι + 1) × Fin (Fintype.card ι + 1) :=
  (⟨(univ.filter (cuts f a).1).card, Nat.lt_succ_of_le (card_le_univ _)⟩,
   ⟨(univ.filter (cuts f a).2).card, Nat.lt_succ_of_le (card_le_univ _)⟩)

private theorem cuts_eq [Fintype ι] {f g : ι → ℚ} {a b : ℚ}
    (h : ∀ i j, f i ≤ f j ↔ g i ≤ g j)
    (hc : counts f a = counts g b) : cuts f a = cuts g b := by
  apply Prod.ext
  · refine equal_on_initial _ _ ?_ (congrArg (fun z => z.1.val) hc)
    intro i j hi hj
    rcases le_total (f j) (f i) with hji | hij
    · exact Or.inl (le_trans hji hi)
    · exact Or.inr (le_trans ((h i j).mp hij) hj)
  · refine equal_on_initial _ _ ?_ (congrArg (fun z => z.2.val) hc)
    intro i j hi hj
    rcases le_total (f j) (f i) with hji | hij
    · exact Or.inl (lt_of_le_of_lt hji hi)
    · exact Or.inr (lt_of_le_of_lt ((h i j).mp hij) hj)

def Aff {n : ℕ} (v : X → Fin n → ℚ) (f : X → ℚ) : Prop :=
  ∃ (b : ℚ) (w : Fin n → ℚ), ∀ x, f x = b + ∑ j, w j * v x j

variable {n : ℕ} {v : X → Fin n → ℚ} {f g : X → ℚ}

theorem Aff.const (v : X → Fin n → ℚ) (a : ℚ) : Aff v (fun _ => a) :=
  ⟨a,fun _ => 0,by simp⟩

theorem Aff.coord (v : X → Fin n → ℚ) (i : Fin n) : Aff v (fun x => v x i) :=
  ⟨0, fun j => if i = j then 1 else 0, by simp⟩

theorem Aff.add (hf : Aff v f) (hg : Aff v g) : Aff v (fun x => f x + g x) := by
  obtain ⟨b,w,h⟩ := hf
  obtain ⟨c,u,k⟩ := hg
  refine ⟨b+c,fun j => w j + u j,fun x => ?_⟩
  simp only [h, k, add_mul, sum_add_distrib]
  ring

theorem Aff.mul (a : ℚ) (hf : Aff v f) : Aff v (fun x => a * f x) := by
  obtain ⟨b,w,h⟩ := hf
  refine ⟨a*b,fun j => a * w j,fun x => ?_⟩
  simp only [h, mul_add, mul_sum, mul_assoc]

theorem Aff.sub (hf : Aff v f) (hg : Aff v g) : Aff v (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.mul (-1))

theorem Aff.div (hf : Aff v f) (a : ℚ) : Aff v (fun x => f x / a) := by
  simpa only [div_eq_inv_mul] using hf.mul a⁻¹

private theorem split_one {v : X → Fin (n+1) → ℚ} (hf : Aff v f) :
    ∃ (a : ℚ) (b : X → ℚ), Aff (fun x j => v x (Fin.succ j)) b ∧
      ∀ x, f x = a * v x 0 + b x := by
  obtain ⟨c,w,h⟩ := hf
  refine ⟨w 0, fun x => c + ∑ j : Fin n, w j.succ * v x j.succ,
    ⟨c, fun j => w j.succ, fun _ => rfl⟩, ?_⟩
  intro x
  rw [h, Fin.sum_univ_succ]
  ring

/-- Arrangement count, with equality retained on every hyperplane. -/
theorem signs (n : ℕ) {ι : Type*} [Fintype ι] (v : X → Fin n → ℚ)
    (f : X → ι → ℚ) (hf : ∀ i, Aff v (fun x => f x i)) :
    Coded (fun x => cuts (f x) 0) (cost n (Fintype.card ι)) := by
  induction n generalizing ι with
  | zero =>
    refine ⟨fun _ => ⟨0, by simp [cost]⟩, fun x y _ => ?_⟩
    have he : f x = f y := by
      funext i
      obtain ⟨a,w,h⟩ := hf i
      simpa using (h x).trans ((by simp : a + ∑ j, w j * v x j = a + ∑ j, w j * v y j).trans (h y).symm)
    exact congrArg (fun t => cuts t 0) he
  | succ n ih =>
    choose a b hb he using fun i => split_one (hf i)
    let v' : X → Fin n → ℚ := fun x j => v x j.succ
    let t (x : X) (i : ι) : ℚ := if a i = 0 then b i x else (-1 * b i x) / a i
    let g (x : X) (i : Option ι) := i.elim 0 (t x)
    have hg (i) : Aff v' (fun x => g x i) := by
      cases i with
      | none => exact Aff.const _ _
      | some i =>
        by_cases h : a i = 0
        · simpa [g, t, h] using (show Aff v' (b i) from hb i)
        · simpa [g, t, h] using (show Aff v' _ from ((hb i).mul (-1)).div (a i))
    let z (x : X) (ij : Option ι × Option ι) := g x ij.1 - g x ij.2
    have hz := ih v' z (fun ij => (hg ij.1).sub (hg ij.2))
    have ht : Coded (fun x => counts (t x) (v x 0))
        ((Fintype.card ι + 1) * (Fintype.card ι + 1)) := by
      simpa only [Fintype.card_prod, Fintype.card_fin] using
        (Coded.of_code (out := fun x => counts (t x) (v x 0))
          (fun x => counts (t x) (v x 0)) (fun _ _ e => e))
    rw [Fintype.card_prod, Fintype.card_option] at hz
    refine (hz.pair ht).determines ?_
    intro x y eq
    have hz' : cuts (z x) 0 = cuts (z y) 0 := congrArg Prod.fst eq
    have hle (i j) : g x i ≤ g x j ↔ g y i ≤ g y j := by
      simpa [cuts, z] using Iff.of_eq (congrFun (congrArg Prod.fst hz') (i,j))
    have hlt (i j) : g x i < g x j ↔ g y i < g y j := by
      simp only [← not_le, hle]
    have ht' := cuts_eq (f := t x) (g := t y)
      (fun i j => hle (some i) (some j)) (a := v x 0) (b := v y 0) (congrArg Prod.snd eq)
    have hboth (i) : (f x i ≤ 0 ↔ f y i ≤ 0) ∧ (f x i < 0 ↔ f y i < 0) := by
      rw [he i x, he i y]
      have hl : t x i ≤ v x 0 ↔ t y i ≤ v y 0 :=
        Iff.of_eq (congrFun (congrArg Prod.fst ht') i)
      have hr : t x i < v x 0 ↔ t y i < v y 0 :=
        Iff.of_eq (congrFun (congrArg Prod.snd ht') i)
      rcases lt_trichotomy (a i) 0 with h | h | h
      · simp only [t, h.ne, ite_false, neg_one_mul, div_le_iff_of_neg h, div_lt_iff_of_neg h] at hl hr
        constructor <;> constructor <;> intro h₀
        · have := hl.mp (by linarith)
          linarith
        · have := hl.mpr (by linarith)
          linarith
        · have := hr.mp (by linarith)
          linarith
        · have := hr.mpr (by linarith)
          linarith
      · simpa [g, t, h] using And.intro (hle (some i) none) (hlt (some i) none)
      · simp only [t, h.ne', ite_false, neg_one_mul, div_le_iff₀ h, div_lt_iff₀ h] at hl hr
        constructor <;> constructor <;> intro h₀
        · by_contra! hn
          have := hr.mpr (by linarith)
          linarith
        · by_contra! hn
          have := hr.mp (by linarith)
          linarith
        · by_contra! hn
          have := hl.mpr (by linarith)
          linarith
        · by_contra! hn
          have := hl.mp (by linarith)
          linarith
    exact Prod.ext (funext fun i => propext (hboth i).1) (funext fun i => propext (hboth i).2)

end Arrangement
end Pinning
