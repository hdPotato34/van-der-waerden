import DTransferPaths

/-! The intermediate state after propagating from a common core.
The original coordinates of every source are retained for matching. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Transport Transport.Walk
open scoped Classical BigOperators

abbrev Label (n : ℕ) (R : Type) := (Fin n → ℤ) × (R → R → ℤ)

structure Frame (n N p : ℕ) (T R : Type) where
  f : T → Description n p R
  S : T → Finset (Index N n)
  A : T → Finset (Index N n)
  labels : Finset (Label n R)
  src : T → Index N n → Index N n
  label : T → Index N n → Label n R

variable {n N p k H m J B₀ : ℕ} [NeZero n] [NeZero N] [NeZero p]
  {T R : Type} [Fintype T] [Nonempty T] [Fintype R] {L B γ Qstar : ℝ}
  {d : Data n p k H T R} {C₀ : Menu (Fin n) (ZMod p)}
  {o : Fin n → ZMod p} {v s : ℕ} {E : Finset (Index N n)}

structure Staged (d : Data n p k H T R) (C : Menu (Fin n) (ZMod p))
    (o : Fin n → ZMod p) (v : ℕ) (Z : Finset (Index N n)) (L B γ : ℝ) (s : ℕ)
    (f : Frame n N p T R) : Prop where
  avail : ∀ a, d.w a ∈ keys C
  good : ∀ x ∈ Z, AllGood d.D d.A d.b d.η C (physical o v x)
  valid : ∀ a, (f.f a).Valid v L s
  dom : ∀ a, ∀ x ∈ f.S a, (f.f a).dom (coords p x)
  sub : ∀ a, f.A a ⊆ f.S a
  core : ∀ a, Core (near (f.S a)) (sigma n L) (toler (Fintype.card T) γ)
    (commonMin n (Fintype.card T) γ L) (f.A a)
  count : (f.labels.card:ℝ) ≤ exp B
  source : ∀ a, ∀ x ∈ Z, f.src a x ∈ f.A a
  index : ∀ a, ∀ x ∈ Z, f.label a x ∈ f.labels
  shift : ∀ a, ∀ x ∈ Z, ordinary x + (f.label a x).1 = ordinary (f.src a x)
  rows : ∀ a, ∀ x ∈ Z, Rows (f.label a x).2 (exp B / exp L)
  eqn : ∀ a, ∀ x ∈ Z, IdentityAt (v:ZMod p) (exp B) (exp B*(1/(N:ℝ)^4))
    (d.V (d.w a) (physical o v x)) (mv (f.label a x).2 ((f.f a).eval (coords p (f.src a x))))
    (column d.V C (d.w a) (physical o v x))

omit [NeZero p] [Fintype R] in
theorem widen {U : Type} [Fintype U] {a a' ε ε' : ℝ} {v : ZMod p}
    {K F : R → ZMod p} {u : U → ZMod p} (h : IdentityAt v a ε K F u)
    (ha : a ≤ a') (he : ε ≤ ε') : IdentityAt v a' ε' K F u := by
  obtain ⟨M,e,hM,he',hh⟩ := h
  exact ⟨M,e,hM.mono ha,fun j => Scales.Upper.Quiet.mono (he' j) he,hh⟩

theorem stage (h : Ready d C₀ o v E L s)
    (hf : Front C₀ k H (Fintype.card T) J m L Qstar γ d.η)
    (hB : d.b^2 = (B₀:ℝ)) (hbudget : B = budget (Fintype.card R) J B₀ L)
    (he : 100*(n:ℝ)*omitted E ≤ (Fintype.card (Index N n):ℝ)) :
    ∃ (C : Menu (Fin n) (ZMod p)) (Z : Finset (Index N n)) (f : Frame n N p T R),
      (∀ i, C₀ i ⊆ C i) ∧ Within d.A C₀ C m J ∧ Z ⊆ E ∧
      (omitted Z:ℝ) ≤ 8*n*omitted E + γ*Fintype.card (Index N n) ∧
      Staged d C o v Z L B γ s f := by
  subst B
  obtain ⟨f,S,A,q,C,Z,hf',hc,hZ,hl,hs⟩ := from_cores h hf he
  have hL : 0 ≤ L := by linarith [hf.L_min]
  have hB' : 1 ≤ B₀ := by exact_mod_cast (hB ▸ one_le_pow₀ d.bound : 1 ≤ (B₀:ℝ))
  have hw (a : T) (y : Index N n) (hy : y ∈ Z) :
      ∃ z u, z ∈ A a ∧ u ∈ records R (increments q) J B₀ ∧
        ordinary y + u.1 = ordinary z ∧ Rows u.2 ((B₀:ℝ)^J) ∧
        IdentityAt (v:ZMod p) (exp L*(3*(B₀:ℝ)^2)^J) ((B₀:ℝ)^J*(1/(N:ℝ)^4))
          (d.V (d.w a) (physical o v y)) (mv u.2 ((f a).eval (coords p z)))
          (column d.V (C J) (d.w a) (physical o v y)) := by
    obtain ⟨x,hx,hj,hp,hs'⟩ := (hs y hy).2 a
    have hinit := ((hf' a).2.1 (x 0) ((hf' a).2.2.1 hx)).2.2
    let F := fun t : Fin n → ℤ => (f a).eval (fun i => (t i:ZMod p))
    have hF (z : Index N n) : F (ordinary z) = (f a).eval (coords p z) := by
      unfold coords
      simp only [F,ordinary,Int.cast_natCast]
    rw [← hF] at hinit
    obtain ⟨u,hu,hu',hr,hi⟩ := endpoint (F := F) d.lists (h.avail a) d.bound hB
      (one_le_exp_iff.mpr hL) (by positivity) hc hp hs' hinit
    rw [hu',hF,hj] at hi
    rw [hj] at hu'
    exact ⟨x 0,u,hx,hu,hu',hr,hi⟩
  choose! z u hz hu he' hr hi using hw
  have hb := budget_bounds (ρ := Fintype.card R) (J := J) hB' hL
  refine ⟨C J,Z,⟨f,S,A,records R (increments q) J B₀,z,u⟩,hc.sub le_rfl,hc.within le_rfl,hZ,hl,
    ⟨fun a => keys_mono (hc.sub le_rfl) (h.avail a),fun y hy => (hs y hy).1,?_,
      fun a x hx => ((hf' a).2.1 x hx).2.1,fun a => (hf' a).2.2.1,
      fun a => (hf' a).2.2.2,card_records_budget _ le_rfl hB' hL,hz,hu,he',?_,?_⟩⟩
  · intro a
    have hn : (A a).Nonempty := by
      by_contra hem
      have hd := (hf' a).2.2.2.1
      rw [not_nonempty_iff_eq_empty.mp hem] at hd
      simp [density] at hd
      linarith [sigma_pos n L]
    obtain ⟨x,hx⟩ := hn
    exact ((hf' a).2.1 _ ((hf' a).2.2.1 hx)).1
  · intro a y hy
    apply (hr a y hy).mono
    rw [le_div_iff₀ (exp_pos _),mul_comm]
    exact hb.2.2
  · intro a y hy
    apply widen (hi a y hy) hb.2.1
    exact mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left (by positivity)
      (one_le_exp_iff.mpr hL)).trans hb.2.2) (by positivity)

#print axioms stage

end Scales.Double.Transfer
