import DPacketChance
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

/-! Cube neighbourhoods in an arbitrary finite product. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Function
open scoped Classical BigOperators

def bit (p : Prop) : ℝ := if p then 1 else 0

theorem bit_nn (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num
theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> norm_num
theorem bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit,hp,hq]

variable {U V : Type} [Fintype U] [Fintype V]

theorem mean_sq [Nonempty U] (f : U → ℝ) : (𝔼 x, f x)^2 ≤ 𝔼 x, (f x)^2 := by
  simpa using expect_mul_sq_le_sq_mul_sq univ (fun _ : U => (1:ℝ)) f

theorem mean_two_sq [Nonempty U] [Nonempty V] (f : U → V → ℝ) :
    (𝔼 x, 𝔼 y, f x y)^2 ≤ 𝔼 x, 𝔼 y, (f x y)^2 :=
  (mean_sq _).trans (expect_le_expect fun x _ => mean_sq (f x))

def density (s : Finset U) : ℝ := (s.card:ℝ) / Fintype.card U

theorem mean_mem (s : Finset U) : (𝔼 x, bit (x ∈ s)) = density s := by
  rw [Fintype.expect_eq_sum_div_card]
  unfold density
  have he (x : U) : bit (x ∈ s) = if x ∈ s then 1 else 0 := by by_cases hx : x ∈ s <;> simp [bit,hx]
  simp only [he,sum_boole,filter_mem_eq_inter,univ_inter]

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [Nonempty G]

theorem resample (i : I) (f : (I → G) → ℝ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 a, f (update x i a) := by
  let e : (I → G) × G → (I → G) × G := fun p => (update p.1 i p.2,p.1 i)
  have he : Involutive e := by rintro ⟨x,a⟩; simp [e]
  calc
    _ = 𝔼 x, 𝔼 _ : G, f x := by simp
    _ = _ := by
      rw [← expect_product', ← expect_product', univ_product_univ]
      exact Fintype.expect_equiv (⟨e,e,he,he⟩ : Equiv.Perm _) _ _ fun p => by
        change f p.1 = f (e (e p)).1
        rw [he p]

def blend (x z : I → G) (s : Finset I) := fun i => if i ∈ s then z i else x i

def Complete (D : Finset (I → G)) (T : Finset I) (x z : I → G) : Prop :=
  ∀ s ⊆ T, blend x z s ∈ D

variable {T : Finset I} {i : I} {D : Finset (I → G)}

omit [Fintype I] [Fintype G] [Nonempty G] in
theorem complete_off (hi : i ∉ T) (x z : I → G) (a : G) :
    Complete D T x (update z i a) ↔ Complete D T x z := by
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  have he : blend x (update z i a) s = blend x z s := by
    funext j
    by_cases hj : j = i
    · simp [blend,hj,show i ∉ s from fun h => hi (hs h)]
    · simp [blend,hj]
  rw [he]

omit [Fintype I] [Fintype G] [Nonempty G] in
theorem complete_insert (hi : i ∉ T) (x z : I → G) (a b : G) :
    Complete D (insert i T) (update x i a) (update z i b) ↔
      Complete D T (update x i a) z ∧ Complete D T (update x i b) z := by
  have one (s : Finset I) (hs : s ⊆ T) :
      blend (update x i a) (update z i b) (insert i s) = blend (update x i b) z s := by
    funext j
    by_cases hj : j = i
    · simp [blend,hj,show i ∉ s from fun h => hi (hs h)]
    · simp [blend,hj]
  constructor
  · intro h
    refine ⟨(complete_off hi _ _ b).mp (fun s hs => h _ (hs.trans (subset_insert _ _))),?_⟩
    intro s hs
    rw [← one _ hs]
    exact h _ (insert_subset_insert _ hs)
  · rintro ⟨ha,hb⟩ s hs
    by_cases h : i ∈ s
    · have he := subset_insert_iff.mp hs
      rw [← insert_erase h, one _ he]
      exact hb _ he
    · exact (complete_off hi _ _ b).mpr ha _ ((subset_insert_iff_of_notMem h).mp hs)

def cubes (D : Finset (I → G)) (T : Finset I) :=
  𝔼 x, 𝔼 z, bit (Complete D T x z)

theorem cubes_succ (hi : i ∉ T) : (cubes D T)^2 ≤ cubes D (insert i T) := by
  let f := fun (x z : I → G) (a : G) => bit (Complete D T (update x i a) z)
  have he : cubes D T = 𝔼 x, 𝔼 z, 𝔼 a, f x z a := by
    unfold cubes
    rw [resample i]
    exact expect_congr rfl fun x _ => expect_comm _ _ _
  rw [he]
  apply (mean_two_sq _).trans
  unfold cubes
  rw [resample i (fun x => 𝔼 z, bit (Complete D (insert i T) x z))]
  apply expect_le_expect
  intro x _
  rw [expect_comm (s := univ) (t := univ) (f := fun a z =>
    bit (Complete D (insert i T) (update x i a) z))]
  conv_rhs => rw [resample i]
  apply expect_le_expect
  intro z _
  simp only [complete_insert hi,bit_and,← expect_mul,← mul_expect,f,sq]
  exact le_rfl

theorem cubes_bound (D : Finset (I → G)) (T : Finset I) :
    density D ^ (2^T.card) ≤ cubes D T := by
  induction T using Finset.induction_on with
  | empty =>
    have he (x z : I → G) : Complete D ∅ x z ↔ x ∈ D := by
      have h : blend x z ∅ = x := by funext i; simp [blend]
      simp [Complete,h]
    simp [cubes,he,mean_mem]
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi,pow_succ, pow_mul]
    exact (pow_le_pow_left₀ (by unfold density; positivity) ih 2).trans (cubes_succ hi)

#print axioms cubes_bound
end Scales.Double.Transfer
