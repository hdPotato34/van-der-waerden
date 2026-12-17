import DTransportColumn
import DTransportBox
import DTransportBatches

/-! Apply the integer row induction along one of the selected paths. -/

noncomputable section
namespace Scales.Double.Transport
open Finset Delete Walk
open scoped Classical

variable {p N n : ℕ} {R U : Type}

def IdentityAt [Fintype U] (v : ZMod p) (a ε : ℝ)
    (K F : R → ZMod p) (u : U → ZMod p) : Prop :=
  ∃ (C : R → U → ℤ) (err : R → ZMod p),
    Rows C a ∧ (∀ j, Small v (err j) ε) ∧ K = F + mv C u + err

variable [Fintype R] [NeZero p] [NeZero N] {k H m J B : ℕ}
  {D : Box (ZMod p) n → Finset (ZMod p)} {A : Offsets (Fin n) (ZMod p) k H}
  {C₀ : Menu (Fin n) (ZMod p)} {C : ℕ → Menu (Fin n) (ZMod p)}
  {w : Key (Fin n) (ZMod p)} {o : Box (ZMod p) n} {v : ZMod p}
  {V : Key (Fin n) (ZMod p) → Box (ZMod p) n → R → ZMod p}
  {E : Finset (Index N n)} {x : ℕ → Index N n} {q : ℕ → Proposal N n}
  {b η a ε : ℝ} {F : Box ℤ n → R → ZMod p}

/-- The pair (displacement, primary matrix) belongs to a list fixed by
the proposal schedule alone. All auxiliary arguments are terminal. -/
theorem endpoint (hV : ∀ w t, Lists (values D A w t) (V w t))
    (hw : w ∈ keys C₀) (hb : 1 ≤ b) (hB : b^2 = (B:ℝ))
    (ha : 1 ≤ a) (he : 0 ≤ ε) (hc : History A (fun l => (q l).1) (delta v q) C₀ C m J)
    (hp : Path shift E q J x) (hs : Success D A b η J J C (fun j => physical o v (x j)))
    (hstart : IdentityAt v a ε (V w (physical o v (x 0))) (F (ordinary (x 0)))
      (column V C₀ w (physical o v (x 0)))) :
    ∃ u ∈ records R (increments q) J B,
      ordinary (x J) + u.1 = ordinary (x 0) ∧ Rows u.2 ((B:ℝ)^J) ∧
      IdentityAt v (a*(3*(B:ℝ)^2)^J) ((B:ℝ)^J*ε)
        (V w (physical o v (x J))) (mv u.2 (F (ordinary (x J)+u.1)))
        (column V (C J) w (physical o v (x J))) := by
  let K := fun j => V w (physical o v (x j))
  let U := fun j => column V (C j) w (physical o v (x j))
  have hm (j : ℕ) (hj : j < J) : Step (B:ℝ) (K j) (U j) (K (j+1)) (U (j+1)) := by
    rw [← hB]
    exact (hs.2 j hj).step hV (keys_mono (hc.sub hj.le) hw) (hc.inc hj)
  have hinit : IdentityAt v a ε (K 0) (F (ordinary (x 0))) (U 0) := by
    unfold U K
    rw [hc.1]
    exact hstart
  obtain ⟨M,e,hM,he',hi⟩ := hinit
  have hB' : 1 ≤ (B:ℝ) := hB ▸ one_le_pow₀ hb
  obtain ⟨P,M',e',hP,hM',he'',hfin⟩ := terminal
    (Aux := fun j => Aux R (C j) w) (K := K) (U := U) hB' ha he hM hi he' hm
  have hd := path_offsets hp
  have hP' : Rows P (↑(B^J) : ℝ) := by rwa [Nat.cast_pow]
  have hx : ordinary (x J) + (ordinary (x 0) - ordinary (x J)) = ordinary (x 0) :=
    add_sub_cancel _ _
  refine ⟨(_,P),mem_product.mpr ⟨hd,hP'.mem_matrices⟩,hx,hP,M',e',hM',he'',?_⟩
  simpa only [hx] using hfin

#print axioms endpoint

end Scales.Double.Transport
