import DTransport
import DTransportReach
import DPacketMove

/-! A cyclic proposal determines at most two ordinary non-hold displacements.
The true affine image of the box uses these same displacements in ZMod p. -/

noncomputable section
namespace Scales.Double.Transport
open Finset Function Delete Walk
open scoped Classical

variable {N n p J : ℕ} [NeZero N]

abbrev Index (N n : ℕ) := Box (ZMod N) n
abbrev Proposal (N n : ℕ) := Fin n × ZMod N

def ordinary (x : Index N n) : Box ℤ n := fun i => (x i).val

def physical (o : Box (ZMod p) n) (v : ZMod p) (x : Index N n) : Box (ZMod p) n :=
  fun i => o i + v*(ordinary x i : ZMod p)

def disp (d : ZMod N) (u : Bool) : ℤ :=
  if u then (d.val:ℤ)-N else d.val

def increments (q : ℕ → Proposal N n) (t : ℕ) (j : Fin 3) : Box ℤ n :=
  if j = 0 then 0 else jump (q t).1 (disp (q t).2 (decide (j = 2)))

def delta (v : ZMod p) (q : ℕ → Proposal N n) (t : ℕ) (u : Bool) : ZMod p :=
  v * (disp (q t).2 u : ZMod p)

theorem val_step (x d : ZMod N) : ∃ u, ((x+d).val:ℤ) = x.val + disp d u := by
  rcases lt_or_ge (x.val+d.val) N with h | h
  · exact ⟨false, by rw [ZMod.val_add_of_lt h]; simp [disp]⟩
  · exact ⟨true, by rw [ZMod.val_add_of_le h, Nat.cast_sub h, Nat.cast_add]; simp [disp,add_sub_assoc]⟩

theorem ordinary_step (x : Index N n) (q : Proposal N n) :
    ∃ u, ordinary (shift q x) = ordinary x + jump q.1 (disp q.2 u) := by
  obtain ⟨u,hu⟩ := val_step (x q.1) q.2
  refine ⟨u,?_⟩
  funext i
  change (((x i + jump q.1 q.2 i).val):ℤ) = ((x i).val:ℤ) + jump q.1 (disp q.2 u) i
  by_cases hi : i = q.1
  · simpa [hi,jump] using hu
  · simp [hi,jump]

variable {q : ℕ → Proposal N n} {x : ℕ → Index N n} {Y : Finset (Index N n)}

theorem path_offsets (hp : Path shift Y q J x) :
    ordinary (x 0) - ordinary (x J) ∈ offsets (increments q) J := by
  apply mem_offsets (x := fun t => ordinary (x t))
  intro t ht
  rcases hp.2 t ht with hh | hh
  · exact ⟨0,by simp [hh,increments]⟩
  rw [hh]
  obtain ⟨u,hu⟩ := ordinary_step (x t) (q t)
  cases u
  · exact ⟨1,hu⟩
  · exact ⟨2,hu⟩

theorem path_physical (o : Box (ZMod p) n) (v : ZMod p) (hp : Path shift Y q J x)
    {t : ℕ} (ht : t < J) :
    physical o v (x (t+1)) = physical o v (x t) ∨
      ∃ u, physical o v (x (t+1)) = move (physical o v (x t)) (q t).1 (delta v q t u) := by
  rcases hp.2 t ht with hh | hh
  · exact Or.inl (congrArg _ hh)
  rw [hh]
  obtain ⟨u,hu⟩ := ordinary_step (x t) (q t)
  refine Or.inr ⟨u,?_⟩
  funext i
  by_cases hi : i = (q t).1
  · simp [physical,move,hi,hu,jump,delta,mul_add,add_assoc]
  · simp [physical,move,hi,hu,jump]

#print axioms path_offsets
#print axioms path_physical

end Scales.Double.Transport
