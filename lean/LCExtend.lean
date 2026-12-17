import LCNormalize

/-! Bounds for the integer coefficients of the next representation. -/
noncomputable section
namespace Scales.Convolution.Carry
open Finset
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {b : I → ℕ}

variable {M : ℕ} {P : Basis I G k}

theorem star_bound {A B : ℕ} {a b : G → ℤ}
    (ha : ∀ i, |a i| ≤ (A:ℤ)) (hb : ∀ i, |b i| ≤ (B:ℤ)) (x : G) :
    |starSum a b x| ≤ ((Fintype.card G * A * B:ℕ):ℤ) := by
  unfold starSum
  calc
    _ ≤ ∑ i, |a i * b (x-i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : G, (A:ℤ)*B :=
      sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (ha i) (hb _) (abs_nonneg _) (by simp)
    _ = _ := by simp [mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem small_pair (hP : Small P b M) (a : I → ℕ) (ha : ∀ i, a i ≤ 2*b i)
    (j : Fin k) (x : G) : |P.run a j x| ≤ ((Fintype.card G * M * M:ℕ):ℤ) := by
  let s i := min (a i) (b i)
  let t i := a i - s i
  have he : a = s + t := funext fun i => by simp only [Pi.add_apply,s,t];omega
  rw [he,P.combine]
  refine star_bound (hP s (fun _ => min_le_right _ _) j) (hP t ?_ j) x
  intro i
  obtain hh := ha i
  dsimp only [t,s]
  omega

theorem power_bound (hm : 2 ≤ M) (hg : Fintype.card G ≤ M)
    {f : G → ℤ} (hf : ∀ x, |f x| ≤ ((M^3:ℕ):ℤ))
    {i : ℕ} (hi : i ≤ 2) (x : G) : |power f i x| ≤ ((M^7:ℕ):ℤ) := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · have h : 1 ≤ M^7 := Nat.one_le_pow _ M (by omega)
    rw [power,spike]
    split <;> simp only [abs_one,abs_zero] <;> omega
  · rw [power,power,star_one']
    exact le_trans (hf x) (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) (by decide)))
  · rw [power,power,power,star_one']
    refine (star_bound hf hf x).trans (Int.ofNat_le.mpr ?_)
    calc
      _ ≤ M * M^3 * M^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg)
      _ = _ := by ring

omit [Fintype I] [DecidableEq I] in
theorem small_extend (hm : 2 ≤ M) (hg : Fintype.card G ≤ M)
    (hP : Small P b M) {N : Fin k → G → ℤ} (hN : ∀ j x, |N j x| ≤ ((M^3:ℕ):ℤ)) :
    Small (P.extend N) (next b) (M^16) := by
  intro a ha j x
  refine (star_bound (power_bound hm hg (hN j) (show a none ≤ 2 from ha none))
    (small_pair hP (fun i => a (some i)) (fun i => ha (some i)) j) x).trans (Int.ofNat_le.mpr ?_)
  calc
    _ ≤ M * M^7 * (M * M * M) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hg)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg))
    _ = M^11 := by ring
    _ ≤ M^16 := Nat.pow_le_pow_right (by omega) (by decide)

theorem small_carry (hm : 2 ≤ M) (hv : Fintype.card (Slot b) * Fintype.card G ≤ M)
    (hP : Small P b M) {L : Slot b → G → ℝ} (hL : Bounded L) :
    Small (P.extend (carry P b L)) (next b) (M^16) := by
  have hg : Fintype.card G ≤ M :=
    (Nat.le_mul_of_pos_left _ (Fintype.card_pos (α:=Slot b))).trans hv
  refine small_extend hm hg hP fun j x => (carry_bound hP hL j x).trans (Int.ofNat_le.mpr ?_)
  have hm' : 1 ≤ M * M := Nat.mul_pos (by omega) (by omega)
  calc
    _ ≤ M * M + M * M := Nat.add_le_add (Nat.mul_le_mul_right _ hv) hm'
    _ = M * M * 2 := (mul_two _).symm
    _ ≤ M * M * M := Nat.mul_le_mul_left _ hm
    _ = M^3 := by ring


end Scales.Convolution.Carry
