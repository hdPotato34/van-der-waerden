import LSBandSpec

/-! A progression crossing at most one grid line. Integer division handles
negative starts and a point landing exactly on a boundary. -/
namespace Scales.Convolution.Pieces
open scoped Classical

theorem coarser {M N : ℕ} (h : M ∣ N) {a b : ℤ}
    (he : a/(M:ℤ) = b/(M:ℤ)) : a/(N:ℤ) = b/(N:ℤ) := by
  obtain ⟨n,rfl⟩ := h
  rw [Nat.cast_mul,← Int.ediv_ediv_of_nonneg (by positivity),
    ← Int.ediv_ediv_of_nonneg (by positivity),he]

theorem cut (a : ℤ) {k d M : ℕ} (h : k*d < M) :
    ∃ c : ℕ, c ≤ k ∧
    (∀ i : Fin c, (a+(i.val:ℤ)*d)/(M:ℤ) = a/M) ∧
    (∀ i : Fin (k-c), (a+(c:ℤ)*d+(i.val:ℤ)*d)/(M:ℤ) = a/M+1) := by
  have hM : (0:ℤ) < M := by exact_mod_cast (show 0 < M by omega)
  have hspan : (k:ℤ)*d < M := by exact_mod_cast h
  have htop := (Int.ediv_le_iff_le_mul hM).mp (le_refl (a/M))
  let y := fun i : ℕ => (a+(i:ℤ)*d)/(M:ℤ)
  have hy : Monotone y := by
    intro i j hij
    exact Int.ediv_le_ediv hM (add_le_add_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hij : (i:ℤ) ≤ j) (by positivity)) _)
  have hp : ∃ i : ℕ, i = k ∨ a/M < y i := ⟨k,Or.inl rfl⟩
  let c := Nat.find hp
  have hc : c ≤ k := Nat.find_min' hp (Or.inl rfl)
  refine ⟨c,hc,?_,?_⟩
  · intro i
    have hlo : a/M ≤ y i.val := by simpa [y] using hy (Nat.zero_le i.val)
    exact le_antisymm (not_lt.mp (fun he => Nat.find_min hp i.isLt (Or.inr he))) hlo
  · intro i
    have hi := i.isLt
    have hc' : a/M < y c :=
      (Nat.find_spec hp).resolve_left (show c ≠ k by omega)
    have hu : y k ≤ a/M + 1 := (Int.ediv_le_iff_le_mul hM).mpr (by linarith)
    have hl := hc'.trans_le (hy (Nat.le_add_right c i.val))
    have hh := (hy (show c+i.val ≤ k by omega)).trans hu
    have he : y (c+i.val) = a/M+1 := by omega
    simpa only [y,Nat.cast_add,add_mul,add_assoc] using he

end Scales.Convolution.Pieces
