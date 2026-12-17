import DTransportShared
import DTransportExpand
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Common proposal selection on the cyclic index box. A positive cyclic
displacement or a hold at each step suffices. The proof uses a shorter
schedule than the reflected-walk construction and gives prescribed paths
before any of the auxiliary bridge choices.
-/

noncomputable section
namespace Scales.Double.Transport.Walk
open Finset Real
open scoped Classical

variable {P γ : ℝ} {J : ℕ}

theorem small_tail {n Q : ℝ} (hn : 1 ≤ n) (hq : 0 < Q) (hg : 0 < γ)
    (hJ : 16*n*(P+log (100*Q/γ)) ≤ J) :
    (1-1/(8*n)/2)^J * (Q*exp P) ≤ γ/100 := by
  have hn' : 0 < n := by linarith
  have hu : 1/(8*n) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have he : -(1/(8*n)/2)+1 = 1-1/(8*n)/2 := by ring
  have hi := add_one_le_exp (-(1/(8*n)/2))
  rw [he] at hi
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hi J)
    (show 0 ≤ Q*exp P by positivity))
  rw [← exp_nat_mul, mul_left_comm, ← exp_add]
  have hneg : J * -(1/(8*n)/2)+P ≤ -log (100*Q/γ) := by
    field_simp
    linarith
  apply le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hneg) hq.le)
  rw [exp_neg, exp_log (by positivity)]
  exact le_of_eq (by field_simp)

theorem schedule_suffices {n Q : ℝ} (hn : 1 ≤ n) (hq : 1 ≤ Q)
    (hg : 0 < γ) (hgu : γ ≤ 1) (hp : 0 ≤ P)
    (hJ : 100000*n^2*(1+P+log (100*Q/γ)) ≤ J) :
    16*n*(P+log (100*Q/γ)) ≤ J := by
  have hl : 0 ≤ log (100*Q/γ) := log_nonneg (by rw [le_div_iff₀ hg]; linarith)
  apply le_trans _ hJ
  exact mul_le_mul (by nlinarith) (by linarith) (by linarith) (by positivity)

variable {T G : Type} [Fintype T] [Nonempty T] [Fintype G] [AddCommGroup G]
variable {n : ℕ} [NeZero n]

omit [Fintype G] [AddCommGroup G] in
theorem general_proposals {X D : Type} [Fintype X] [Nonempty X] [Fintype D] [Nonempty D]
    {d : D → Equiv.Perm X} (h : Stochastic (kernel d)) (hex : Expands (kernel d) n)
    {R : T → Type} (r : ∀ a, X → R a) (E : Finset X)
    (he : 100*(n:ℝ)*(univ \ E).card ≤ (Fintype.card X:ℝ))
    (hb : ∀ a, ((E.image (r a)).card:ℝ) ≤ exp P) (hg : 0 < γ)
    (hJ : 16*(n:ℝ)*(P+log (100*Fintype.card T/γ)) ≤ J) :
    ∃ (b : ∀ a, R a) (q : ℕ → D) (Y Z : Finset X),
      Y ⊆ E ∧ Y.Nonempty ∧ Z ⊆ Y ∧
      ((univ \ Z).card:ℝ) ≤ 8*n*(univ \ E).card + (γ/100)*Fintype.card X ∧
      ∀ a, ∀ y ∈ Z, ∃ x, r a (x 0) = b a ∧ x J = y ∧ Path d Y q J x := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hnp : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  obtain ⟨Y,hye,hy,hsize,hc⟩ := prune h hex hn E he
  have hu : 1/(8*(n:ℝ)) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨b,q,Z,hz,hmiss,hpath⟩ :=
    shared r J h hc (by positivity) hu hy hye hb
  refine ⟨b,q,Y,Z,hye,hy,hz,?_,hpath⟩
  have htail := small_tail hn (pos_card T) hg hJ
  have hc' : ((univ \ Z).card:ℝ) = (univ \ Y).card + ((Y \ Z).card:ℝ) := by
    have hy' := card_sdiff_add_card_eq_card (subset_univ Y)
    have hz' := card_sdiff_add_card_eq_card (subset_univ Z)
    have hyz := card_sdiff_add_card_eq_card hz
    exact_mod_cast (by omega : (univ \ Z).card = (univ \ Y).card + (Y \ Z).card)
  rw [hc']
  apply add_le_add hsize
  apply hmiss.trans
  rw [mul_comm (γ/100)]
  exact (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity))

def omitted {X : Type} [Fintype X] (A : Finset X) := (univ \ A).card

/-- Apply to G = ZMod N, which need not be a field. The bound counts all
points outside Z, including the original exceptional set. Each task uses
just one of its records, chosen inside the core Y. -/
theorem proposals {R : T → Type} (r : ∀ a, Box G n → R a) (E : Finset (Box G n))
    (he : 100*(n:ℝ)*(omitted E) ≤ (Fintype.card (Box G n):ℝ))
    (hb : ∀ a, ((E.image (r a)).card:ℝ) ≤ exp P) (hg : 0 < γ)
    (hJ : 16*(n:ℝ)*(P+log (100*Fintype.card T/γ)) ≤ J) :
    ∃ (b : ∀ a, R a) (q : ℕ → Fin n × G) (Y Z : Finset (Box G n)),
      Y ⊆ E ∧ Y.Nonempty ∧ Z ⊆ Y ∧
      ((omitted Z):ℝ) ≤ 8*n*(omitted E) + (γ/100)*Fintype.card (Box G n) ∧
      ∀ a, ∀ y ∈ Z, ∃ x, r a (x 0) = b a ∧ x J = y ∧ Path shift Y q J x :=
  general_proposals refresh_stochastic refresh_expands r E he hb hg hJ

#print axioms proposals
#print axioms schedule_suffices

end Scales.Double.Transport.Walk
