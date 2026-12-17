import DTransferMatch
import DTransferPin
import DTransferPayoff

/-! A label, a paired sample, and two wrap vectors determine every affine
edge offset. No auxiliary coefficient enters these choices. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Function Records Transport Transport.Walk
open scoped Classical BigOperators

variable {n N U p v e M W k H s : ℕ} [NeZero N] [NeZero U] [NeZero p]
  {T R : Type} [Fintype T] [Fintype R] {L B γ β : ℝ}
  {d : Data n p k H T R} {C : Menu (Fin n) (ZMod p)} {o : Fin n → ZMod p}
  {Z : Finset (Index N n)} {f : Frame n N p T R} {l : Index N n}

def shiftedOrigin (p : ℕ) (l : Index N n) (d : Fin n → ℤ) : Fin n → ZMod p :=
  fun i => coords p l i + (d i:ZMod p)

theorem source_affine (hl : Plain U e l) (he : 1 ≤ e) {z : Index U n} {x : Index N n}
    {r : Fin n → ℤ} (hr : ordinary (embed l e z) + r = ordinary x) (p : ℕ) :
    coords p x = atPoint (shiftedOrigin p l r) e (coords p z) := by
  funext i
  have hh := congrArg (fun t : ℤ => (t:ZMod p)) (congrFun hr i)
  simp only [Pi.add_apply,ordinary,hl.coord he,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    Nat.cast_add,Nat.cast_mul] at hh
  simp only [coords,atPoint,shiftedOrigin]
  rw [← hh]
  ring

theorem connector_affine (hl : Plain U e l) (he : 1 ≤ e) (z : Index U n)
    (d : Index N n) (p : ℕ) :
    ∃ wrap : Fin n → Bool, coords p (embed l e z+d) =
      atPoint (shiftedOrigin p l (fun i => disp (d i) (wrap i))) e (coords p z) := by
  choose wrap hw using fun i => val_step (embed l e z i) (d i)
  exact ⟨wrap,source_affine hl he (funext fun i => (hw i).symm) _⟩

abbrev Code (f : Frame n N p T R) (M : ℕ) :=
  ↥f.labels × Fin M × (Fin n → Bool) × (Fin n → Bool)

omit [NeZero N] [NeZero p] [Fintype T] [Fintype R] in
theorem card_code (f : Frame n N p T R) (M : ℕ) :
    Fintype.card (Code f M) = f.labels.card * M * 4^n := by
  simp only [Code,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_bool,← mul_pow]
  ring

abbrev Draws (P : T → Patch n p N U) (M : ℕ) :=
  ∀ a, Fin M → (P a).Ω × Index N n

def itinerary (P : T → Patch n p N U) (r : Draws P M) (l : Index N n)
    (a : T) (c : Code f M) :=
  route (shiftedOrigin p l c.1.val.1) ((P a).offset (r a c.2.1).1 c.2.2.1)
    (shiftedOrigin p l fun i => disp ((r a c.2.1).2 i) (c.2.2.2 i))

/-- A code witnessing the required matching and increments. -/
def Works (dsc : Description n p R) (g : Edge n → Bool → Fin n → ZMod p)
    (x u y : Fin n → ZMod p) (e : ZMod p) : Prop :=
  (∀ j, UsableEdge dsc g e x j) ∧
  ∀ a ∈ dsc.active, (∑ j : Edge n, (a.val (atPoint (g j false) e x) -
      a.val (atPoint (g j true) e x))) = a.val u - a.val y

omit [NeZero N] [NeZero p] [Fintype R] in
theorem works_of_route {dsc : Description n p R} {S : Finset (Index N n)}
    {u y c : Index N n} {u' y' c' x : Fin n → ZMod p}
    (hd : ∀ z ∈ S, dsc.dom (coords p z)) (hu : near S u c) (hy : near S y c)
    (hu' : coords p u = atPoint u' e x) (hy' : coords p y = atPoint y' e x)
    (hc' : coords p c = atPoint c' e x) :
    Works dsc (route u' y' c') x (coords p u) (coords p y) e := by
  constructor
  · intro j b
    rw [← route_coords hu' hy' hc']
    exact hd _ (route_valid hu hy j b)
  · intro a _
    simp only [← route_coords hu' hy' hc']
    exact route_sum u y c (fun z => a.val (coords p z))

theorem matched_code (hs : Staged d C o v Z L B γ s f)
    {P : T → Patch n p N U} (hp : ∀ a, (P a).Valid (f.f a) (f.A a) e v W β)
    (hl : Plain U e l) (he : 1 ≤ e) (r : Draws P M) (z : Index U n)
    (hz : embed l e z ∈ Z) (a : T)
    (hm : ∃ j, Matched (P a) (f.S a) (embed l e z) (f.src a (embed l e z)) z (r a j)) :
    ∃ (c : Code f M) (y : Fin n → ZMod p), c.1.val = f.label a (embed l e z) ∧
      (∀ g ∈ (f.f a).nodes, Scales.Upper.Quiet ((v:ZMod p)*(e:ZMod p)*g.val y) (1/(W:ℝ)^6)) ∧
      Works (f.f a) (itinerary P r l a c) (coords p z)
        (coords p (f.src a (embed l e z))) y e := by
  obtain ⟨j,hh,hu,hy⟩ := hm
  obtain ⟨b,hb⟩ := (hp a).affine z (r a j).1
  obtain ⟨b',hb'⟩ := connector_affine hl he z (r a j).2 p
  refine ⟨(⟨_,hs.index a _ hz⟩,j,b,b'),_,rfl,(hp a).small z _ hh,?_⟩
  exact works_of_route (hs.dom a) hu hy (source_affine hl he (hs.shift a _ hz) p)
    (funext hb) hb'

#print axioms matched_code

end Scales.Double.Transfer
