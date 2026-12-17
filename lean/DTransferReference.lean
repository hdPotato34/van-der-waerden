import DTransferStage
import DTransferPatch

/-!
Select reference domains using the actual source maps. No equidistribution
of those maps is assumed. After the dense quiet patches are fixed, discard
sources for which over half of the patch hits are bad partners.
-/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Transport Transport.Walk
open scoped Classical BigOperators

variable {X : Type} [Fintype X]

theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p
  · simp [bit,hp,h hp]
  · simpa [bit,hp] using bit_nn q

theorem markov (s : Finset X) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (c : ℝ) :
    c*(𝔼 x, bit (x ∈ s ∧ c < f x)) ≤ 𝔼 x, bit (x ∈ s) * f x := by
  rw [mul_expect]
  apply expect_le_expect
  intro x _
  by_cases hx : x ∈ s
  · by_cases hh : c < f x
    · simpa [bit,hx,hh] using hh.le
    · simpa [bit,hx,hh] using hf x
  · simp [bit,hx]

theorem split_filter (s : Finset X) (P : X → Prop) [DecidablePred P] :
    density s = density (s.filter P) + 𝔼 x, bit (x ∈ s ∧ ¬P x) := by
  rw [← mean_mem,← mean_mem,← expect_add_distrib]
  apply expect_congr rfl
  intro x _
  by_cases hx : x ∈ s <;> by_cases hp : P x <;> simp [bit,hx,hp]

variable {N n p U W v e : ℕ} [NeZero N] {R : Type}
  {Z S A : Finset (Index N n)} {src : Index N n → Index N n}
  {σ δ τ β : ℝ}

def badMass (S Z : Finset (Index N n)) (src : Index N n → Index N n)
    (τ : ℝ) (y : Index N n) :=
  𝔼 x, bit (x ∈ Z) * bit (common (near S) (src x) y < τ)

def refs (S A Z : Finset (Index N n)) (src : Index N n → Index N n)
    (δ τ : ℝ) := A.filter fun y => badMass S Z src τ y ≤ 2*δ

theorem refs_dense (hδ : 0 < δ) (hc : Core (near S) σ δ τ A)
    (hs : ∀ x ∈ Z, src x ∈ A) :
    σ/8 ≤ density (refs S A Z src δ τ) := by
  have hh : (𝔼 y, bit (y ∈ A) * badMass S Z src τ y) ≤ δ*density A := by
    simp only [badMass,mul_expect]
    rw [expect_comm]
    apply expect_le univ_nonempty
    intro x _
    by_cases hx : x ∈ Z
    · simp only [show bit (x ∈ Z) = 1 by simp [bit,hx],one_mul,mean_filter]
      exact hc.2 _ (hs x hx)
    · simpa [hx,bit] using mul_nonneg hδ.le (dens_nn A)
  have hm := (markov A (badMass S Z src τ)
    (fun _ => expect_nonneg fun _ _ => mul_nonneg (bit_nn _) (bit_nn _))
    (2*δ)).trans hh
  have he := split_filter A (fun y => badMass S Z src τ y ≤ 2*δ)
  simp only [not_le] at he
  change density A = density (refs S A Z src δ τ) + _ at he
  apply le_of_mul_le_mul_left _ hδ
  linarith [mul_le_mul_of_nonneg_left hc.1 hδ.le,congrArg (δ * ·) he]

def hitMass (P : Patch n p N U) := 𝔼 ω, bit (P.hit 0 ω)

def badHit (S : Finset (Index N n)) (τ : ℝ) (P : Patch n p N U) (u : Index N n) :=
  𝔼 ω, bit (P.hit 0 ω) * bit (common (near S) u (P.point 0 ω) < τ)

def Usable (S : Finset (Index N n)) (τ : ℝ) (P : Patch n p N U) (u : Index N n) :=
  badHit S τ P u ≤ hitMass P/2

theorem bad_sources {P : Patch n p N U} {f : Description n p R}
    (hp : P.Valid f (refs S A Z src δ τ) e v W β) (hb : 0 < β) :
    (𝔼 x, bit (x ∈ Z ∧ ¬Usable S τ P (src x))) ≤ 4*δ := by
  have hm : (𝔼 x, bit (x ∈ Z)*badHit S τ P (src x)) ≤ hitMass P*(2*δ) := by
    simp only [badHit,mul_expect]
    rw [expect_comm,hitMass,expect_mul]
    apply expect_le_expect
    intro ω _
    by_cases h : P.hit 0 ω
    · have hh := (mem_filter.mp (hp.mem 0 ω h)).2
      simp only [show bit (P.hit 0 ω) = 1 by simp [bit,h],one_mul]
      exact hh
    · simp [bit,h]
  have hh : 0 < hitMass P := hb.trans_le hp.mass
  have ht := (markov Z (fun x => badHit S τ P (src x))
    (fun _ => expect_nonneg fun _ _ => mul_nonneg (bit_nn _) (bit_nn _))
    (hitMass P/2)).trans hm
  simp only [Usable,not_le]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < hitMass P/2)
  linarith

theorem usable_hits {P : Patch n p N U} {f : Description n p R} {u : Index N n}
    (hp : P.Valid f A e v W β) (hu : Usable S τ P u) (z : Index U n) :
    β/2 ≤ 𝔼 ω, bit (P.hit z ω ∧ τ ≤ common (near S) u (P.point z ω)) := by
  have he (w : Index U n) : (𝔼 ω, bit (P.hit w ω ∧ τ ≤ common (near S) u (P.point w ω))) =
      𝔼 ω, bit (P.hit w ω)*(1-bit (common (near S) u (P.point w ω) < τ)) := by
    apply expect_congr rfl
    intro ω _
    rcases lt_or_ge (common (near S) u (P.point w ω)) τ with ht | ht
    · simp [bit,ht,ht.not_ge]
    · simp [bit,ht,ht.not_gt]
  rw [he,hp.law z (fun y => 1-bit (common (near S) u y < τ))]
  simp only [mul_sub,mul_one,expect_sub_distrib]
  change β/2 ≤ hitMass P - badHit S τ P u
  unfold Usable at hu
  linarith [show β ≤ hitMass P from hp.mass]

#print axioms refs_dense
#print axioms bad_sources

end Scales.Double.Transfer
