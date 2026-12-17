import LHGrid
import CyclicRadix

/-! A radix orbit, extended periodically to all integer inputs and
zero-padded in the ambient group of the measurement tree. -/
noncomputable section
namespace Scales.Convolution
open Hankel
open scoped Classical

variable {n N b Q p k : ℕ}

def gridNum (n b : ℕ) : Grid n b ≃ Fin (b^n) :=
  Fintype.equivFinOfCardEq (by simp [Grid])

def radixNumer (b Q : ℕ) (i : Ambient n N) : ℕ :=
  if h : ∀ v, (i v).val < b then
    Q^((gridNum n b) (fun v => ⟨(i v).val,h v⟩)).val
  else 0

def radixFreq (b Q p : ℕ) (i : Ambient n N) : ℝ := (radixNumer b Q i : ℝ) / p

def radixPoint (n N b Q p : ℕ) (a : ℤ) (i : Ambient n N) : ℝ :=
  Int.fract (radixFreq b Q p i * a)

theorem radixFreq_embed [NeZero N] (hN : b ≤ N) (v : Fin (b^n)) :
    radixFreq b Q p (embed N ((gridNum n b).symm v)) = (Q:ℝ)^v.val / p := by
  let i := (gridNum n b).symm v
  have h : ∀ j, (embed N i j).val < b :=
    fun j => (embed_val hN i j).trans_lt (i j).isLt
  have he : (fun j => (⟨(embed N i j).val,h j⟩ : Fin b)) = i :=
    funext fun j => Fin.ext (embed_val hN i j)
  change radixFreq b Q p (embed N i) = _
  rw [radixFreq, radixNumer, dite_eq_left h, he, show gridNum n b i = v from Equiv.apply_symm_apply _ _,
    Nat.cast_pow]

theorem radix_support (a : ℤ) (i : Ambient n N) (hi : ¬ (∀ v, (i v).val < b)) :
    radixPoint n N b Q p a i = 0 := by
  simp [radixPoint, radixFreq, radixNumer, hi, Int.fract]

theorem radix_mod (n N b Q : ℕ) (hp : 0 < p) (a : ℤ) :
    radixPoint n N b Q p (a%p) = radixPoint n N b Q p a := by
  funext i
  have he : (a : ℝ) = (↑(a%p : ℤ) : ℝ) + (p:ℝ) * (↑(a/p : ℤ) : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv a p).symm
  have hf : radixFreq b Q p i * (p:ℝ) = (radixNumer b Q i : ℝ) :=
    div_mul_cancel₀ _ (by positivity)
  unfold radixPoint
  rw [he, mul_add, ← mul_assoc, hf, ← Int.cast_natCast (radixNumer b Q i),
    ← Int.cast_mul, Int.fract_add_intCast]

theorem radix_mod_nat (n N b Q : ℕ) (hp : 0 < p) (a : ℕ) :
    radixPoint n N b Q p (a%p : ℕ) = radixPoint n N b Q p a := by
  rw [Int.natCast_emod, radix_mod n N b Q hp]

theorem radix_separation [NeZero N] (hN : b ≤ N) (hQ : 2 ≤ Q) (hp : 0 < p)
    (hsize : p ≤ Q^(b^n)) {a c : ℤ} (hne : a%p ≠ c%p) :
    ∃ i, 1 / (2*(Q:ℝ)) ≤ |radixPoint n N b Q p a i - radixPoint n N b Q p c i| := by
  let A := (a%p).toNat
  let C := (c%p).toNat
  have ha : (A:ℤ) = a%p := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hc : (C:ℤ) = c%p := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hne' : C%p ≠ A%p := by
    intro h
    have h' := congrArg (fun u : ℕ => (u:ℤ)) h
    simp only [Int.natCast_emod,ha,hc,Int.emod_emod] at h'
    exact hne h'.symm
  have h2 : 2*Q/2 = Q := by omega
  obtain ⟨v,hv⟩ := Scales.Table.cyclic_separation (D := b^n) (Q := 2*Q)
    (by omega) hp (by rwa [h2]) hne'
  refine ⟨embed N ((gridNum n b).symm v), ?_⟩
  rw [← radix_mod n N b Q hp a, ← radix_mod n N b Q hp c, ← ha, ← hc,
    radixPoint, radixPoint, radixFreq_embed hN v, Int.cast_natCast, Int.cast_natCast]
  simpa only [Scales.Table.cyclicRadix, h2, Nat.cast_mul, Nat.cast_ofNat] using hv

theorem radix_affine (n N b Q p : ℕ) (a d : ℤ) :
    ∃ u v : Ambient n N → ℝ, ∀ (j : Fin k) i,
      radixPoint n N b Q p (a+j.val*d) i = Int.fract (u i + v i * (j.val:ℝ)) := by
  refine ⟨fun i => radixFreq b Q p i * a, fun i => radixFreq b Q p i * d, ?_⟩
  intro j i
  rw [radixPoint, Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_add, mul_comm (j.val:ℝ), mul_assoc]

theorem radix_stair (n N b Q p : ℕ) (a d m : ℤ) (e : Fin k → ℤ) :
    ∃ u v w : Ambient n N → ℝ, ∀ (j : Fin k) i,
      radixPoint n N b Q p (m*(a+j.val*d+e j)) i =
        Int.fract (u i + v i * (j.val:ℝ) + w i * (e j:ℝ)) := by
  let z := fun i : Ambient n N => radixFreq b Q p i * m
  refine ⟨fun i => z i * a, fun i => z i * d, z, ?_⟩
  intro j i
  simp only [radixPoint,z,Int.cast_mul,Int.cast_add,Int.cast_natCast]
  congr 1
  ring

end Scales.Convolution
