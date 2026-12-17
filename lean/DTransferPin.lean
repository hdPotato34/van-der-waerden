import DTransferFaceEval
import DTransferRoute

/-! The same usable anchor can be substituted in both ends of an edge.
All nodes of the selected description share the domain and the anchor. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Records Function Transport
open scoped Classical BigOperators

variable {p n s : ℕ} {R : Type} {v e : ZMod p} {L : ℝ}
  {d : Description n p R} {o : Edge n → Bool → Fin n → ZMod p}
  {x u y : Fin n → ZMod p} {a : Edge n → ZMod p}

def fixed (o : Edge n → Bool → Fin n → ZMod p) (e : ZMod p) (a : Edge n → ZMod p)
    (j : Edge n) (b : Bool) :=
  update (o j b) j.2 (o j b j.2 + e*a j)

def UsableEdge (d : Description n p R) (o : Edge n → Bool → Fin n → ZMod p)
    (e : ZMod p) (x : Fin n → ZMod p) (j : Edge n) :=
  ∀ b, d.dom (atPoint (o j b) e x)

theorem fixed_eq (j : Edge n) (b : Bool) :
    sub (axes j.2) (fixed o e a j b) e x = atPoint (o j b) e (update x j.2 (a j)) := by
  funext i
  by_cases hi : i = j.2 <;> simp [fixed,axes,sub,atPoint,hi,mem_erase]

theorem fixed_dom (h : ∀ j : Edge n, UsableEdge d o e (update x j.2 (a j)) j) :
    faceDomain d (fixed o e a) e x := by
  intro j b
  rw [fixed_eq]
  exact h j b

theorem endpoint_eq (hoff : ∀ j : Edge n, ∀ i, i ≠ j.2 → o j false i = o j true i)
    (j : Edge n) (b : Bool) (c : ZMod p) :
    atPoint (o j b) e (update x j.2 c) =
      update (atPoint (o j false) e x) j.2 (o j b j.2 + e*c) := by
  funext i
  by_cases hi : i = j.2
  · simp [hi,atPoint]
  · cases b <;> simp [hi,atPoint,hoff j i hi]

theorem pin_diff (h : d.Valid v L (s+1))
    (hoff : ∀ j : Edge n, ∀ i, i ≠ j.2 → o j false i = o j true i)
    (j : Edge n) (hx : UsableEdge d o e x j) (ha : UsableEdge d o e (update x j.2 (a j)) j)
    {f : Node (Fin n) p} (hf : f ∈ d.active) :
    f.val (sub (axes j.2) (fixed o e a j false) e x) -
        f.val (sub (axes j.2) (fixed o e a j true) e x) =
      f.val (atPoint (o j false) e x) - f.val (atPoint (o j true) e x) := by
  have h0 (b : Bool) := endpoint_eq (e := e) (x := x) hoff j b (x j.2)
  simp only [update_eq_self] at h0
  unfold UsableEdge at hx ha
  have hx' (b) : d.dom (update (atPoint (o j false) e x) j.2 (o j b j.2 + e*x j.2)) := by
    rw [← h0 b]
    exact hx b
  simp only [endpoint_eq hoff] at ha
  rw [fixed_eq,fixed_eq,endpoint_eq hoff,endpoint_eq hoff]
  conv_rhs => rw [h0 false,h0 true]
  apply h.cert.line f (h.sub hf) j.2 _ _ _ _ _ (ha false) (ha true) (hx' false) (hx' true)
  ring

theorem pin_eval [Fintype R] (h : d.Valid v L (s+1))
    (hoff : ∀ j : Edge n, ∀ i, i ≠ j.2 → o j false i = o j true i)
    (hx : ∀ j, UsableEdge d o e x j)
    (ha : ∀ j : Edge n, UsableEdge d o e (update x j.2 (a j)) j)
    (ht : ∀ f ∈ d.active, (∑ j : Edge n, (f.val (atPoint (o j false) e x) -
      f.val (atPoint (o j true) e x))) = f.val u - f.val y) (P : R → R → ℤ) :
    mv P (d.eval u) = (reduced d s P (fixed o e a) e).eval x + mv P (d.eval y) := by
  apply reduced_eval h (fixed_dom ha)
  · intro j i hi
    simp [fixed,hi,hoff j i hi]
  · intro f hf
    exact (sum_congr rfl fun j _ => pin_diff h hoff j (hx j) (ha j) hf).trans (ht f hf)

#print axioms pin_eval

end Scales.Double.Transfer
