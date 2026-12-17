import DTransferDescription
import DTransferTerminal

/-!
# Reducing arity while preserving a penalized payoff

For a bounded payoff choose a single smaller box with explicit inherited
coordinates for every surviving point. The statement keeps the scalar
conditions separate so a schedule can apply it repeatedly. Positive
arity uses a common description core and reference patch per task.
The terminal case uses simultaneous linear return.
-/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Transport Transport.Walk Records
open scoped Classical BigOperators

variable {n N U p k H m J B₀ M K W : ℕ} [NeZero n] [NeZero N] [NeZero U] [Fact p.Prime]
  {T R : Type} [Fintype T] [Nonempty T] [Fintype R] {L L' B γ Qstar pen : ℝ}
  {d : Data n p k H T R} {C₀ : Menu (Fin n) (ZMod p)}
  {o : Fin n → ZMod p} {v s : ℕ} {E : Finset (Index N n)}
  {g : (Fin n → ZMod p) → ℝ}

omit [NeZero n] [NeZero U] [NeZero N] in
theorem References.le {Q : ℕ} (hw : References n N Q W L) : W ≤ N := by
  have hp : 0 < widthCost Q ⌈L⌉₊ n := pow_pos (expense_pos _ _) _
  exact (Nat.le_self_pow hp.ne' _).trans hw.width

private theorem within_block {e : ℕ} {C : Menu (Fin n) (ZMod p)} {Z : Finset (Index N n)}
    {f : Frame n N p T R} {Y : Finset (Index U n)} {l : Index N n}
    {P : T → Patch n p N U}
    (hs : Staged d C o v Z L B γ (s+1) f)
    (h : Reduction n (Fintype.card T) W U M K L B γ (patchDensity n L) L')
    (hp : ∀ a, (P a).Valid (f.f a) (f.A a) e v W (patchDensity n L))
    (hl : Plain U e l) (he : 1 ≤ e) (hN : e*W ≤ N)
    (hy : ∀ z ∈ Y, embed l e z ∈ Z)
    (hu : ∀ z ∈ Y, ∀ a, Usable (f.S a) (commonMin n (Fintype.card T) γ L)
      (P a) (f.src a (embed l e z))) (hγ : 0 < γ) :
    ∃ V ⊆ Y, (Y.card:ℝ) ≤ V.card + (2*γ)*Fintype.card (Index U n) ∧
      Ready d C (origin o v l) (v*e) V L' s := by
  obtain ⟨r,X,hx,h1,hm⟩ := select_samples h hγ hp hu
  obtain ⟨A,V,hv,h2,ha⟩ := select_anchors h hγ hs.count P r l e X
  exact ⟨V,hv.trans hx,by linarith,build_ready hs h hp hl he hN r A V
    (fun z hz => hy z (hx (hv hz))) (fun z hz => hm z (hv hz)) ha⟩

/-- One positive-arity round in the single-box formulation. -/
theorem reduce_round (h : Ready d C₀ o v E L (s+1))
    (hf : Front C₀ k H (Fintype.card T) J m L Qstar γ d.η)
    (hB : d.b^2 = (B₀:ℝ)) (hbudget : B = budget (Fintype.card R) J B₀ L)
    (hU : Reduction n (Fintype.card T) W U M K L B γ (patchDensity n L) L')
    (hw : References n N (Fintype.card T) W L) (hn : N ≤ p)
    (hg : ∀ x, |g x| ≤ 1) (ha : 2 ≤ pen) :
    ∃ (C' : Menu (Fin n) (ZMod p)) (o' : Fin n → ZMod p) (e : ℕ) (Z : Finset (Index U n)),
      C₀ ≤ C' ∧ Within d.A C₀ C' m J ∧ 0 < e ∧ e*U ≤ N ∧
      Ready d C' o' (v*e) Z L' s ∧
      (∀ z ∈ Z, ∃ x ∈ E, physical o' (↑(v*e) : ZMod p) z = physical o v x) ∧
      payoff g o v E (100*n*pen) ≤ payoff g o' (v*e) Z pen + 20*pen*γ := by
  have hγ := hf.rates.gamma_pos
  have hL : 0 ≤ L := by linarith [hf.L_min]
  have hle : U ≤ W := (Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) _).trans hU.width
  by_cases hd : 100*(n:ℝ)*omitted E ≤ (Fintype.card (Index N n):ℝ)
  · obtain ⟨C,Z,f,hc,hwithin,hz,hl,hs⟩ := stage h hf hB hbudget hd
    obtain ⟨e,he,he',P,Y,hp,hy,hl',hu⟩ := prepare hs hn hL hγ hle hw
    have hY : (omitted Y:ℝ) ≤ 100*n*omitted E + 2*γ*Fintype.card (Index N n) := by
      linarith [omitted_card Y,omitted_card Z,show 0 ≤ (n:ℝ)*omitted E by positivity]
    have hstep := (Nat.mul_le_mul_left e hle).trans he'
    have ht : n*(e:ℝ)*U ≤ γ*N := by
      have he'' : (e:ℝ)*W ≤ N := by exact_mod_cast he'
      linarith [mul_le_mul_of_nonneg_left hU.tail (Nat.cast_nonneg (α:=ℝ) e),
        mul_le_mul_of_nonneg_left he'' hγ.le]
    obtain ⟨l,X,hpl,hx,hpay⟩ := subbox ha hg hstep he ht hγ.le hY o v
    obtain ⟨V,hv,hloss,hready⟩ := within_block hs hU hp hpl he he'
      (fun z h => hy (hx z h)) (fun z h => hu _ (hx z h)) hγ
    refine ⟨C,origin o v l,e,V,hc,hwithin,he,hstep,hready,?_,?_⟩
    · intro z h'
      exact ⟨_,hz (hy (hx z (hv h'))),hpl.physical he z o v⟩
    · have hpen : 0 ≤ pen := by linarith
      have htrim := payoff_trim (g := g) (o := origin o v l) (v := v*e) hpen hloss
      linarith [mul_nonneg hpen hγ.le]
  · have ht := hU.tail.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw.le) hγ.le)
    obtain ⟨o',hh⟩ := discard g hg ha hγ.le (hle.trans hw.le) ht hd o v
    refine ⟨C₀,o',1,∅,le_rfl,?_,zero_lt_one,by simpa using hle.trans hw.le,
      ⟨h.avail,by simp,?_⟩,by simp,hh⟩
    · intro i
      exact (card_union_le _ _).trans ((Nat.add_le_add_left (Delete.card_core _) _).trans
        (Nat.le_add_right _ _))
    · intro a
      obtain ⟨r,_,_⟩ := h.desc a
      exact ⟨fun _ => r 0,by simp [(exp_pos L').le],by simp⟩

#print axioms reduce_round
#print axioms terminal_round
end Scales.Double.Transfer
