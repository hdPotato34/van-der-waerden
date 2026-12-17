import DTransportPaths
import DTransportEndpoint
import DTransportBudget

/-!
# One fixed description for each task

The complete interface for propagation.tex. The same menus and retained
indices serve all tasks. Each output uses one translated starting record,
one primary matrix and an unrecorded numerical auxiliary correction.
-/

noncomputable section
namespace Scales.Double.Transport
open Finset Delete Walk Real
open scoped Classical

variable {T R : Type} [Fintype T] [Nonempty T] [Fintype R]
  {p N n : ℕ} [NeZero p] [NeZero N] [NeZero n] {k H m J B : ℕ}
  {D : Box (ZMod p) n → Finset (ZMod p)} {A : Offsets (Fin n) (ZMod p) k H}
  {C₀ : Menu (Fin n) (ZMod p)} {o : Box (ZMod p) n} {v : ZMod p}
  {V : Key (Fin n) (ZMod p) → Box (ZMod p) n → R → ZMod p}
  {E : Finset (Index N n)} {P L b η Q γ : ℝ}

/-- Rate conditions for propagation. Both trial counts may be rounded up,
provided the menu-size and first-failure bounds use the rounded counts. -/
structure Rates (C₀ : Menu (Fin n) (ZMod p)) (k H tasks J m : ℕ)
    (P Q γ η : ℝ) : Prop where
  gamma_pos : 0 < γ
  gamma_le : γ ≤ 1
  eta_nn : 0 ≤ η
  Q_pos : 0 < Q
  P_nn : 0 ≤ P
  J_pos : 1 ≤ J
  steps : 100*(n:ℝ)*(1+P+log (100*tasks/γ)) ≤ J
  trials : 10*log (100*tasks*J*Q/γ) ≤ m
  count : ((∏ i, (1 + (C₀ i).card + ell k H ^ 3 + 8*J*m*ell k H) : ℕ):ℝ) ≤ Q
  loss : 1000*tasks*J^2*Q*m*η ≤ γ

/-- Uniform propagation with explicit bounds, including the original
starting index in the correct description class for each translated term.
The vector V can be any fixed padded enumeration. In particular use
vector L A with lists_vector for stable offset and list positions. -/
theorem propagate {Desc : T → Type} (r : ∀ a, Index N n → Desc a)
    (F : ∀ a, Desc a → Box ℤ n → R → ZMod p) (w : T → Key (Fin n) (ZMod p))
    (hV : ∀ u t, Lists (values D A u t) (V u t)) (hw : ∀ a, w a ∈ keys C₀)
    (hb : 1 ≤ b) (hB : b^2 = (B:ℝ)) (hL : 0 ≤ L)
    (hrate : Rates C₀ k H (Fintype.card T) J m P Q γ η)
    (he : 100*(n:ℝ)*(omitted E) ≤ (Fintype.card (Index N n):ℝ))
    (hr : ∀ a, ((E.image (r a)).card:ℝ) ≤ exp P)
    (hgood : ∀ x ∈ E, AllGood D A b η C₀ (physical o v x))
    (hstart : ∀ a, ∀ x ∈ E,
      IdentityAt v (exp L) (1/(N:ℝ)^4) (V (w a) (physical o v x))
        (F a (r a x) (ordinary x)) (column V C₀ (w a) (physical o v x))) :
    ∃ (f : ∀ a, Desc a) (q : ℕ → Proposal N n) (C' : Menu (Fin n) (ZMod p))
      (Z : Finset (Index N n)),
      (∀ i, C₀ i ⊆ C' i) ∧ Within A C₀ C' m J ∧ Z ⊆ E ∧
      (omitted Z:ℝ) ≤ 8*n*(omitted E) + γ*Fintype.card (Index N n) ∧
      ((records R (increments q) J B).card:ℝ) ≤ exp (budget (Fintype.card R) J B L) ∧
      ∀ y ∈ Z, AllGood D A b η C' (physical o v y) ∧
        ∀ a, ∃ u ∈ records R (increments q) J B,
          (∃ x ∈ E, r a x = f a ∧ ordinary y + u.1 = ordinary x) ∧
          Rows u.2 ((B:ℝ)^J) ∧
          IdentityAt v (exp L*(3*(B:ℝ)^2)^J) ((B:ℝ)^J*(1/(N:ℝ)^4))
            (V (w a) (physical o v y)) (mv u.2 (F a (f a) (ordinary y + u.1)))
            (column V C' (w a) (physical o v y)) := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hq : 1 ≤ (Fintype.card T:ℝ) := by exact_mod_cast Fintype.card_pos
  have hJ := schedule hn hq hrate.gamma_pos hrate.gamma_le hrate.P_nn hrate.steps
  obtain ⟨f,q,C,Z,hc,hz,hl,hs⟩ := paths r he hr hrate.gamma_pos hrate.J_pos hJ hb
    hrate.eta_nn hrate.Q_pos hrate.count hrate.trials hrate.loss hgood
  have hB' : 1 ≤ B := by exact_mod_cast (hB ▸ one_le_pow₀ hb : 1 ≤ (B:ℝ))
  refine ⟨f,q,C J,Z,hc.sub le_rfl,hc.within le_rfl,hz,hl,
    card_records_budget _ le_rfl hB' hL,?_⟩
  intro y hy
  refine ⟨(hs y hy).1,?_⟩
  intro a
  obtain ⟨x,hx,hfinal,hp,hss⟩ := (hs y hy).2 a
  have hx0 := hp.1 0 (Nat.zero_le _)
  have h0 := hstart a (x 0) hx0
  rw [hx] at h0
  obtain ⟨u,hu,hu',hrows,hid⟩ := endpoint hV (hw a) hb hB (one_le_exp_iff.mpr hL)
    (by positivity) hc hp hss h0
  rw [hfinal] at hu' hid
  exact ⟨u,hu,⟨x 0,hx0,hx,hu'⟩,hrows,hid⟩

#print axioms propagate

end Scales.Double.Transport
