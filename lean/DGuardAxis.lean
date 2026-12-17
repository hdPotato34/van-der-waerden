import DGuard
import BatchPeel

/-! Reindex a chosen axis to the front, retaining the natural ordering
of the complementary coordinates given by Fin.succAbove. -/
noncomputable section
namespace Scales.Double.Guard
open Scales.Upper Admissible Finset Function
open scoped Classical BigOperators

variable {p n : ℕ} [Fact p.Prime] {U : ℝ}
local notation "F" => ZMod p

def axis (i : Fin (n+1)) : Equiv.Perm (Fin (n+1) → F) :=
  (Fin.consEquiv (fun _ => F)).symm.trans (Fin.insertNthEquiv (fun _ => F) i)

omit [Fact p.Prime] in
theorem axis_cons (i : Fin (n+1)) (x : F) (h : Fin n → F) :
    axis i (Fin.cons x h) = i.insertNth x h := by
  simp [axis]

omit [Fact p.Prime] in
theorem axis_update (i j : Fin (n+1)) (x : Fin (n+1) → F) (u : F) :
    axis i (update x j u) = update (axis i x) (Fin.cons (α := fun _ => Fin (n+1)) i i.succAbove j) u := by
  obtain ⟨⟨a,h⟩,rfl⟩ := (Fin.consEquiv (fun _ => F)).surjective x
  change axis i (update (Fin.cons a h) j u) = update (axis i (Fin.cons a h)) _ u
  cases j using Fin.cases with
  | zero =>
    have he : update (Fin.cons a h) 0 u = (Fin.cons u h : Fin (n+1) → F) := by
      funext j
      cases j using Fin.cases <;> simp
    rw [he,axis_cons,axis_cons]
    simp
  | succ j =>
    rw [← cons_update,axis_cons,axis_cons]
    simp

theorem admissible_axis (i : Fin (n+1))
    {c : (Fin (n+1) → F) → F → ℂ} (hc : IsAdmissible c) :
    IsAdmissible (fun x => c (axis i x)) := by
  obtain ⟨Z,inst,P,m,rfl⟩ := hc
  let m' : Model p (n+1) P := {
    f := fun x => m.f (axis i x)
    bound := fun x => m.bound (axis i x)
    line := fun x j => m.line (axis i x) (Fin.cons (α := fun _ => Fin (n+1)) i i.succAbove j)
    factor := fun x j t y z => by rw [axis_update,m.factor] }
  exact ⟨Z,inst,P,m',rfl⟩

theorem extract_axis (i : Fin (n+1)) (hu : 8 ≤ U) (hp : U^A0 ≤ (p:ℝ))
    {c : (Fin (n+1) → F) → F → ℂ} (hc : IsAdmissible c)
    (D : Finset (Fin (n+1) → F)) (f : (Fin (n+1) → F) → F)
    (hd : (p:ℝ)^(n+1)/(2*U) ≤ (D.card:ℝ)) (hf : ∀ z ∈ D, 1/U ≤ ‖c z (f z)‖) :
    ∃ P : Piece n p, Valid i U P ∧ ZeroModel P.g ∧ P.dom ⊆ D ∧ P.val = f ∧
      (p:ℝ)^(n+1)/U^A0 ≤ P.dom.card := by
  let e := axis (p := p) i
  let D' := D.map e.symm.toEmbedding
  have hm (z) : z ∈ D' ↔ e z ∈ D := by simp [D']
  have hd' : (p:ℝ)^(n+1)/(2*U) ≤ D'.card := by simpa [D'] using hd
  obtain ⟨T,ht,g,K,hg,hg',h0,h⟩ := extract hu hp (admissible_axis i hc) D'
    (fun x => f (e x)) hd' (fun x hx => hf _ ((hm _).mp hx))
  have he (a : F) (x : Fin n → F) : e (Fin.cons a x) = i.insertNth a x := axis_cons _ _ _
  have he' (a : F) (x : Fin n → F) :
      i.insertNth a x ∈ T.map e.toEmbedding ↔ Fin.cons a x ∈ T := by
    rw [← he]
    simp
  refine ⟨⟨T.map e.toEmbedding,f,g,K⟩,⟨hg',fun x => (h x).1,
    fun x => (h x).2.1,?_,?_⟩,h0,?_,rfl,by simpa using hg⟩
  · intro x
    simpa only [he',he] using (h x).2.2.1
  · intro x
    simpa only [he',he] using (h x).2.2.2
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact (hm _).mp (ht hx)

end Scales.Double.Guard
