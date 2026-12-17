import DTransferCore
import DTransferRates
import DTransportCommon

/-! Choose one whole description and one common core per task. The same
starting index will serve every active term in all rows of that task. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Transport Transport.Walk
open scoped Classical BigOperators

variable {n N Q : ℕ} [NeZero N] {L γ : ℝ} {S Y E : Finset (Index N n)}

theorem sigma_pos (n : ℕ) (L : ℝ) : 0 < sigma n L := exp_pos _
theorem toler_pos (hq : 1 ≤ Q) (hg : 0 < γ) : 0 < toler Q γ := by unfold toler; positivity
theorem common_pos (n : ℕ) (L : ℝ) (hq : 1 ≤ Q) (hg : 0 < γ) :
    0 < commonMin n Q γ L := by
  exact div_pos (mul_pos (toler_pos hq hg) (pow_pos (sigma_pos n L) 3)) (by norm_num)

def near (S : Finset (Index N n)) (x z : Index N n) := Complete S univ x z

omit [NeZero N] in
theorem near_left {x z : Index N n} (h : near S x z) : x ∈ S := by
  have he : blend x z ∅ = x := by funext i; simp [blend]
  simpa only [he] using h ∅ (empty_subset _)

omit [NeZero N] in
theorem near_right {x z : Index N n} (h : near S x z) : z ∈ S := by
  have he : blend x z univ = z := by funext i; simp [blend]
  simpa only [he] using h univ Subset.rfl

theorem seed_density (hL : 2 ≤ L) (hs : S.Nonempty) (hscore : score Y S ≤ exp L)
    (hy : 3*(Fintype.card (Index N n):ℝ) ≤ 4*Y.card) :
    exp (-(L+1)) ≤ density S := by
  have hpos : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hb : 3 ≤ exp L := by linarith [add_one_le_exp L]
  have hs' : (Y.card:ℝ) ≤ (exp L+1)*S.card := by
    apply (div_le_iff₀ hpos).mp
    unfold score at hscore
    linarith
  rw [density,exp_neg,inv_le_comm₀ (exp_pos _) (div_pos hpos (pos_card _)),inv_div,
    div_le_iff₀ hpos,exp_add]
  have hmin : exp L+1 ≤ 3/4*(exp L*exp 1) := by
    nlinarith [add_one_le_exp 1]
  linarith [mul_le_mul_of_nonneg_right hmin hpos.le]

theorem select {R : Type} (r : Index N n → R) (hL : 2 ≤ L)
    (hy : 3*(Fintype.card (Index N n):ℝ) ≤ 4*Y.card)
    (he : Y ⊆ E) (hr : ((E.image r).card:ℝ) ≤ exp L)
    (hq : 1 ≤ Q) (hg : 0 < γ) :
    ∃ b S A, S ⊆ Y ∧ (∀ x ∈ S, r x = b) ∧ A ⊆ S ∧
      Core (near S) (sigma n L) (toler Q γ) (commonMin n Q γ L) A := by
  have hpos : 0 < (Y.card:ℝ) := by linarith [pos_card (Index N n)]
  obtain ⟨b,S,hs,hn,hw,hb⟩ := seed r (card_pos.mp (by exact_mod_cast hpos)) he hr
  have hd : sigma n L ≤ 𝔼 x, 𝔼 z, bit (near S x z) := by
    apply le_trans _ (cubes_bound S univ)
    rw [card_univ,Fintype.card_fin]
    apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le (seed_density hL hn hw hy) _)
    rw [← exp_nat_mul, Nat.cast_pow,Nat.cast_ofNat,sigma]
    exact le_of_eq (by congr 1; ring)
  obtain ⟨A,hA,hsub⟩ := find_core hd (sigma_pos _ _) (toler_pos hq hg)
    (show commonMin n Q γ L = _ from rfl)
  exact ⟨b,S,A,hs,hb,fun x hx => near_left (hsub x hx).choose_spec,hA⟩

theorem core_relative {A : Finset (Index N n)}
    (hc : Core (near S) (sigma n L) (toler Q γ) (commonMin n Q γ L) A) :
    exp (-seedLog n L) * Y.card ≤ (A.card:ℝ) := by
  have hp := sigma_pos n L
  rw [seedLog, exp_neg, exp_log (by positivity),inv_div]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ Y)) (by positivity)).trans
    ((le_div_iff₀ (pos_card _)).mp hc.1)

#print axioms select

end Scales.Double.Transfer
