import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Partition an ordinary interval into progressions of prescribed positive
step v. Within each residue class modulo v the last full block absorbs
any remainder, so no block crosses the end of the interval. -/

namespace Scales.Upper.Blocks
open Finset

structure Cover (p v w : ℕ) where
  N : ℕ
  start : Fin N → ℕ
  len : Fin N → ℕ
  lo : ∀ i, w ≤ len i
  hi : ∀ i, len i < 2*w
  fit : ∀ i t, t < len i → start i + v*t < p
  unique : ∀ i t j u, t < len i → u < len j → start i + v*t = start j + v*u → i = j ∧ t = u
  cover : ∀ x, x < p → ∃ i t, t < len i ∧ x = start i + v*t

variable {p v w : ℕ}

namespace Cover

variable (C : Cover p v w)

noncomputable def equiv : (Σ i, Fin (C.len i)) ≃ Fin p :=
  Equiv.ofBijective (fun z => ⟨C.start z.1 + v*z.2.val, C.fit _ _ z.2.isLt⟩) (by
    constructor
    · rintro ⟨i,t⟩ ⟨j,u⟩ h
      obtain ⟨rfl, he⟩ := C.unique i _ j _ t.isLt u.isLt (congrArg Fin.val h)
      rw [Fin.ext he]
    · intro x
      obtain ⟨i, t, ht, hx⟩ := C.cover x.val x.isLt
      exact ⟨⟨i, ⟨t, ht⟩⟩, Fin.ext hx.symm⟩)

@[simp] theorem equiv_val (i : Fin C.N) (t : Fin (C.len i)) :
    (C.equiv ⟨i,t⟩).val = C.start i + v*t.val := rfl

theorem length_sum : ∑ i, C.len i = p := by
  simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr C.equiv

theorem size : C.N * w ≤ p := calc
  _ = ∑ _ : Fin C.N, w := by simp
  _ ≤ ∑ i, C.len i := sum_le_sum fun i _ => C.lo i
  _ = p := C.length_sum

end Cover

private def width (n w j : ℕ) : ℕ :=
  if j + 1 < n / w then w else n - j*w

private theorem bounds {n j : ℕ} (hw : 0 < w) (hj : j < n / w) :
    w ≤ width n w j ∧ width n w j < 2*w ∧ j*w + width n w j ≤ n := by
  have hlo := (Nat.le_div_iff_mul_le hw).mp (show j + 1 ≤ n / w from hj)
  rw [Nat.add_mul, one_mul] at hlo
  unfold width
  split
  next => omega
  next h =>
    have hhi := (Nat.div_lt_iff_lt_mul hw).mp (show n / w < j + 2 by omega)
    rw [Nat.add_mul] at hhi
    omega

private theorem separated {n i j t : ℕ} (hij : i < j) (hj : j < n / w)
    (ht : t < width n w i) : i*w + t < j*w := by
  rw [width, ite_eq_left (lt_of_le_of_lt hij hj)] at ht
  have hh := Nat.mul_le_mul_right w (show i + 1 ≤ j from hij)
  rw [Nat.add_mul, one_mul] at hh
  omega

private theorem locate {n x : ℕ} (hw : 0 < w) (hn : w ≤ n) (hx : x < n) :
    ∃ j : Fin (n / w), ∃ t, t < width n w j.val ∧ x = j.val*w + t := by
  have hk := Nat.div_pos hn hw
  by_cases h : x / w + 1 < n / w
  · refine ⟨⟨x / w, by omega⟩, x % w, ?_, ?_⟩
    · exact (Nat.mod_lt x hw).trans_eq (ite_eq_left h : width n w (x/w) = w).symm
    · exact (Nat.div_add_mod' x w).symm
  · let j := n / w - 1
    have hj : j < n / w := by unfold j; omega
    have hle := (Nat.le_div_iff_mul_le hw).mp (show j ≤ x / w by unfold j; omega)
    refine ⟨⟨j,hj⟩, x - j*w, ?_, by dsimp; omega⟩
    change x - j*w < width n w j
    rw [width, ite_eq_right (show ¬ j + 1 < n / w by unfold j; omega)]
    omega

/-- Use the quotient by v as position within each residue class, and
enumerate the resulting pairs (residue, block number) by a single Fin. -/
theorem exists_cover (hv : 0 < v) (hw : 0 < w) (hfit : v*w ≤ p) :
    Nonempty (Cover p v w) := by
  let n := fun a : Fin v => (p - 1 - a.val) / v + 1
  have hsub : v ≤ p := (Nat.le_mul_of_pos_right v hw).trans hfit
  have hpos (a : Fin v) (s : ℕ) : s < n a ↔ a.val + v*s < p := by
    unfold n
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hv, Nat.mul_comm s v]
    omega
  have hn (a : Fin v) : w ≤ n a := by
    have hh : w - 1 < n a := by
      rw [hpos]
      have he : v * (w - 1) + v = v*w := by
        rw [← Nat.mul_succ, show (w - 1).succ = w by omega]
      omega
    omega
  let I := Σ a : Fin v, Fin (n a / w)
  let e := (Fintype.equivFin I).symm
  let offset := fun z : I => z.1.val + v*(z.2.val*w)
  let length := fun z : I => width (n z.1) w z.2.val
  refine ⟨⟨Fintype.card I, fun i => offset (e i), fun i => length (e i),
    fun i => (bounds hw (e i).2.isLt).1, fun i => (bounds hw (e i).2.isLt).2.1, ?_, ?_, ?_⟩⟩
  · intro i t ht
    unfold offset
    rw [add_assoc, ← Nat.mul_add, ← hpos]
    exact (Nat.add_lt_add_left ht _).trans_le (bounds hw (e i).2.isLt).2.2
  · intro i t j u ht hu he
    suffices h : e i = e j ∧ t = u from ⟨e.injective h.1, h.2⟩
    generalize e i = a at ht he ⊢
    generalize e j = b at hu he ⊢
    obtain ⟨a, k⟩ := a
    obtain ⟨b, l⟩ := b
    change a.val + v*(k.val*w) + v*t = b.val + v*(l.val*w) + v*u at he
    rw [add_assoc, add_assoc b.val, ← Nat.mul_add, ← Nat.mul_add] at he
    have hab : a = b := by
      apply Fin.ext
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
        using congrArg (· % v) he
    subst b
    have hkl := Nat.eq_of_mul_eq_mul_left hv (Nat.add_left_cancel he)
    have h : k = l := by
      apply Fin.ext
      rcases lt_trichotomy k.val l.val with h | h | h
      · have := separated h l.isLt (show t < width (n a) w k.val from ht)
        omega
      · exact h
      · have := separated h k.isLt (show u < width (n a) w l.val from hu)
        omega
    subst l
    exact ⟨rfl, Nat.add_left_cancel hkl⟩
  · intro x hx
    let a : Fin v := ⟨x % v, Nat.mod_lt x hv⟩
    have he : a.val + v*(x/v) = x := Nat.mod_add_div x v
    have hq := (hpos a (x/v)).mpr (he.trans_lt hx)
    obtain ⟨j, t, ht, h⟩ := locate hw (hn a) hq
    refine ⟨e.symm ⟨a,j⟩, t, ?_, ?_⟩
    · rw [e.apply_symm_apply]
      exact ht
    · rw [e.apply_symm_apply]
      change x = a.val + v*(j.val*w) + v*t
      rw [add_assoc, ← Nat.mul_add, ← h, he]

#print axioms exists_cover
#print axioms Cover.length_sum
#print axioms Cover.size

end Scales.Upper.Blocks
