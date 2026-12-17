import LHSpec

/-! Zero padding and evaluation at a full anti-diagonal. -/
noncomputable section
namespace Scales.Convolution.Hankel
open Finset
open scoped Classical

variable {n N D B G j h : ℕ} [NeZero N]

private theorem star_support {a b : ℕ} (f g : Ambient n N → ℝ)
    (hf : ∀ x, ¬ (∀ v, (x v).val < a) → f x = 0)
    (hg : ∀ x, ¬ (∀ v, (x v).val < b) → g x = 0)
    (x : Ambient n N) (hx : ¬ (∀ v, (x v).val < a+b)) :
    starSum f g x = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases hi : ∀ v, (i v).val < a
  · apply mul_eq_zero_of_right
    apply hg
    intro h'
    apply hx
    intro v
    have hsum := ZMod.val_add_le (i v) ((x-i) v)
    rw [Pi.sub_apply, add_sub_cancel] at hsum
    exact hsum.trans_lt (Nat.add_lt_add (hi v) (h' v))
  · exact mul_eq_zero_of_left (hf i hi) _

theorem support : Support := by
  intro n N D B j G h _ _ z hs x hx
  unfold quad
  rw [show 5*D = 3*D+D+D by omega] at hx
  exact star_support _ z
    (star_support (fun p => (kernel n N D B j G h p : ℝ)) z
      (by intro p hp; simp [kernel,hp]) hs) hs x hx

def embed (N : ℕ) (i : Grid n D) : Ambient n N := fun v => (i v).val

omit [NeZero N] in
theorem embed_val (hN : D ≤ N) (i : Grid n D) (v : Fin n) :
    (embed N i v).val = (i v).val := ZMod.val_natCast_of_lt ((i v).isLt.trans_le hN)

theorem grid_sum (hN : D ≤ N) (f : Ambient n N → ℝ)
    (hf : ∀ x, ¬ (∀ v, (x v).val < D) → f x = 0) :
    ∑ x, f x = ∑ i : Grid n D, f (embed N i) := by
  rw [← sum_subset (filter_subset (fun x : Ambient n N => ∀ v, (x v).val < D) univ)
    (f := f) (by intro x hx h'; exact hf x (fun e => h' (mem_filter.mpr ⟨hx,e⟩)))]
  refine sum_bij' (fun x hx v => ⟨(x v).val, (mem_filter.mp hx).2 v⟩)
    (fun i _ => embed N i) (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _, fun v => (embed_val hN i v).trans_lt (i v).isLt⟩
  · intro x _
    exact funext fun v => ZMod.natCast_zmod_val (x v)
  · intro i _
    exact funext fun v => Fin.ext (embed_val hN i v)
  · intro x _
    exact (congrArg f (funext fun v => ZMod.natCast_zmod_val (x v))).symm

theorem star_grid (hN : D ≤ N) (f z : Ambient n N → ℝ)
    (hs : ∀ x, ¬ (∀ v, (x v).val < D) → z x = 0) (x : Ambient n N) :
    starSum f z x = ∑ i : Grid n D, f (x-embed N i) * z (embed N i) := by
  have hp : starSum f z x = ∑ i, f (x-i) * z i := by
    refine sum_bij' (fun i _ => x-i) (fun i _ => x-i)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun i _ => sub_sub_cancel _ _) (fun i _ => sub_sub_cancel _ _) ?_
    intro i _
    rw [sub_sub_cancel]
  rw [hp]
  exact grid_sum hN _ (fun i hi => mul_eq_zero_of_right _ (hs i hi))

def slot (N : ℕ) (p : Grid n D) : Ambient n N := fun v => ↑(3*D-1-(p v).val)

theorem slot_val (hN : 5*D ≤ N) (p i k : Grid n D) (v : Fin n) :
    3*D-1-((slot N p - embed N i - embed N k) v).val =
      (p v).val + (i v).val + (k v).val ∧
    ((slot N p - embed N i - embed N k) v).val < 3*D := by
  have hs : (slot N p v).val = 3*D-1-(p v).val := ZMod.val_natCast_of_lt (by omega)
  have hi := embed_val (N := N) (by omega) i v
  have hk := embed_val (N := N) (by omega) k v
  have hs' : ((slot N p - embed N i) v).val = (slot N p v).val - (embed N i v).val :=
    ZMod.val_sub (by omega)
  rw [Pi.sub_apply, ZMod.val_sub (by omega)]
  omega

end Scales.Convolution.Hankel
