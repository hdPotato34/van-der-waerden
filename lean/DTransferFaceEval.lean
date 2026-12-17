import DTransferFace

/-! Evaluation and size of the common face description. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Records Transport
open scoped Classical BigOperators

variable {p n s : ℕ} {R : Type} [Fintype R] {v e : ZMod p} {L L' B : ℝ}
  {d : Description n p R} {o : Edge n → Bool → Fin n → ZMod p}
  {P : R → R → ℤ}

def reduced (d : Description n p R) (s : ℕ) (P : R → R → ℤ)
    (o : Edge n → Bool → Fin n → ZMod p) (e : ZMod p) : Description n p R where
  dom := faceDomain d o e
  nodes := faces d o e
  active := terminals d o e s
  coeff := mm (mm P d.coeff) (faceMatrix d o e s)

theorem reduced_valid [NeZero n] (h : d.Valid v L (s+1))
    (hp : Rows P (exp B / exp L)) (hl : 4*n*L ≤ L') (hr : B + log (4*n) ≤ L') :
    (reduced d s P o e).Valid (v*e) L' s := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hL : 0 ≤ L := (Nat.cast_nonneg _).trans h.count
  have hh : L ≤ L' := by nlinarith
  refine ⟨faces_cert h hh,?_,filter_subset _ _,fun f hf => (mem_filter.mp hf).2,?_⟩
  · refine le_trans (Nat.cast_le.mpr (faces_count d o e)) ?_
    push_cast
    exact (mul_le_mul_of_nonneg_left h.count (by positivity)).trans hl
  · apply ((hp.mul h.rows (exp_pos _).le).mul (face_rows h) (by positivity)).mono
    apply le_trans _ (exp_le_exp.mpr hr)
    rw [div_mul_cancel₀ _ (exp_pos _).ne', exp_add,exp_log (by positivity)]

omit [Fintype R] in
theorem select_eval (h : d.Valid v L (s+1)) (j : Edge n)
    (b : Bool) (f : ↥d.active) (x : Fin n → ZMod p) :
    mv (selectFace d o e s j b) (fun g => g.val.val x) f =
      if j.2 ∈ f.val.axes then f.val.val (sub (axes j.2) (o j b) e x) else 0 := by
  refine (pickIf_sum (face_active (o := o) (e := e) h f j b) (fun g => g.val x)).trans ?_
  by_cases hh : j.2 ∈ f.val.axes <;> simp [hh,face,Node.pull]

omit [Fintype R] in
theorem face_eval (h : d.Valid v L (s+1)) {x : Fin n → ZMod p}
    (hx : faceDomain d o e x) (hoff : ∀ j : Edge n, ∀ i, i ≠ j.2 → o j false i = o j true i)
    (f : ↥d.active) :
    mv (faceMatrix d o e s) (fun g => g.val.val x) f =
      ∑ j : Edge n, (f.val.val (sub (axes j.2) (o j false) e x) -
        f.val.val (sub (axes j.2) (o j true) e x)) := by
  rw [faceMatrix,mv_sum_sub]
  apply sum_congr rfl
  intro j _
  rw [select_eval h, select_eval h]
  by_cases hj : j.2 ∈ f.val.axes
  · simp [hj]
  have he : f.val.val (sub (axes j.2) (o j false) e x) =
      f.val.val (sub (axes j.2) (o j true) e x) := by
    apply h.cert.dep _ (h.sub f.property) _ (hx _ _) _ (hx _ _)
    intro i hi
    have hn : i ≠ j.2 := fun he => hj (he ▸ hi)
    simp [sub,hoff j i hn]
  simp [hj,he]

theorem reduced_eval (h : d.Valid v L (s+1)) {x u y : Fin n → ZMod p}
    (hx : faceDomain d o e x) (hoff : ∀ j : Edge n, ∀ i, i ≠ j.2 → o j false i = o j true i)
    (ht : ∀ f ∈ d.active, (∑ j : Edge n, (f.val (sub (axes j.2) (o j false) e x) -
        f.val (sub (axes j.2) (o j true) e x))) = f.val u - f.val y) :
    mv P (d.eval u) = (reduced d s P o e).eval x + mv P (d.eval y) := by
  have he : (fun f : ↥d.active => f.val.val u) =
      mv (faceMatrix d o e s) (fun g => g.val.val x) + fun f : ↥d.active => f.val.val y := by
    funext f
    rw [Pi.add_apply,face_eval h hx hoff,ht _ f.property,sub_add_cancel]
  simp only [Description.eval,reduced,he,mv_add]
  exact congrArg (· + mv P (d.eval y))
    (((mm_mv (mm P d.coeff) (faceMatrix d o e s) (fun g => g.val.val x)).trans
      (mm_mv P d.coeff _)).symm)

#print axioms reduced_eval
#print axioms reduced_valid

end Scales.Double.Transfer
