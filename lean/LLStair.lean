import LLOrbit
import LLCross

/-! Multiplicity for floor progressions with an auxiliary multiplier. -/
noncomputable section
namespace Scales.Convolution
open Hankel

variable {k n N b B H t T p m : ℕ}

theorem cancel_phase (hp : Nat.Prime p) (hm : 0 < m) (hmp : m < p)
    {a c : ℤ} (h : a%p ≠ c%p) : ((m:ℤ)*a)%p ≠ ((m:ℤ)*c)%p := by
  let A := (a%p).toNat
  let C := (c%p).toNat
  have ha : (A:ℤ) = a%p := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hc : (C:ℤ) = c%p := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  intro he
  have he' : m*A ≡ m*C [MOD p] := by
    change m*A%p = m*C%p
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,Int.natCast_emod,Int.natCast_mul,Int.natCast_mul,ha,hc]
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.mul_emod (m:ℤ) (c%p),
      Int.emod_emod, ← Int.mul_emod]
    exact he
  have hh : A%p = C%p := Nat.ModEq.cancel_left_of_coprime
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm hmp)) he'
  have e := congrArg (fun u : ℕ => (u:ℤ)) hh
  simp only [Int.natCast_emod,ha,hc,Int.emod_emod] at e
  exact h e

def stairMultiplier (k p : ℕ) := p/(10*k^2)

theorem stairMultiplier_bounds (hk : 2 ≤ k) (hp : 10*k^2 ≤ p) :
    let m := stairMultiplier k p
    0 < m ∧ m < p ∧ 1 ≤ 20*(k:ℝ)^2*((m:ℝ)/p) ∧ 10*(k:ℝ)^2*((m:ℝ)/p) ≤ 1 := by
  let m := stairMultiplier k p
  have h2 : 2 ≤ 10*k^2 := by nlinarith
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < 10*k^2)).mpr (by simpa using hp)
  have hl : 10*k^2*m ≤ p := Nat.mul_div_le _ _
  have hm' : m < p := by nlinarith [Nat.mul_le_mul_right m h2]
  have hh : p ≤ 20*k^2*m := by
    have h : p < 10*k^2*(m+1) := Nat.lt_mul_div_succ p (by omega : 0 < 10*k^2)
    nlinarith [Nat.mul_le_mul_left (10*k^2) hm]
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ⟨hm,hm',?_,?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ hp0, one_mul]
    exact_mod_cast hh
  · rw [← mul_div_assoc, div_le_iff₀ hp0, one_mul]
    exact_mod_cast hl

private theorem bin_large (hk : 2 ≤ k) (hb : 2 ≤ b) (hB : k^(100*b^2) ≤ B) (hH : 2 ≤ H) :
    40*(k:ℝ)^3 < (B:ℝ)^H := by
  have h : 40 < k^6 := lt_of_lt_of_le (by decide : 40 < 2^6) (Nat.pow_le_pow_left hk _)
  have he : 9 ≤ 100*b^2 := by nlinarith
  have h1 : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hh : 40*k^3 < B^H := calc
    _ < k^6*k^3 := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = k^9 := by rw [← pow_add]
    _ ≤ _ := ((Nat.pow_le_pow_right (by omega) he).trans hB).trans
      (Nat.le_self_pow (by omega) _)
  exact_mod_cast hh

theorem radix_floor [NeZero N]
    (hk : 2 ≤ k) (hn : 0 < n) (hb : 2 ≤ b) (hd : 2^t ≤ b)
    (hN : 5^t*b ≤ N) (hH : 100*n*(5^t*b)+2 ≤ H)
    (hB : k^(100*b^2) ≤ B) (hK : (2*n*(5^t*b)^n+2)^8 ≤ B)
    (hT : (b^n)^t ≤ 2^T) (hD : 5^t*b ≤ 2^T)
    (hp : Nat.Prime p) (hkp : 10*k^2 ≤ p) (hsize : p ≤ (B^((b^n)^t))^(b^n))
    (a d : ℝ) (f : Fin k → ℤ) (hf : ∀ j, f j = ⌊a+d*(j.val:ℝ)⌋)
    (hs : ∀ j l, j ≠ l → f j%p ≠ f l%p)
    (J : Finset (Fin k))
    (hr : ∀ j ∈ J, ∀ l ∈ J,
      radixLabel n N b B H t T p (stairMultiplier k p * f j) =
      radixLabel n N b B H t T p (stairMultiplier k p * f l)) :
    J.card ≤ 2^t := by
  by_cases hJ : J.card ≤ 1
  · exact hJ.trans (Nat.succ_le_of_lt (by positivity))
  let m := stairMultiplier k p
  obtain ⟨hm,hmp,hl,hu⟩ := stairMultiplier_bounds hk hkp
  refine radix_linear hk hn hb hd hN hH hB hK hT hD hp.pos hsize
    (fun j => (m:ℤ)*f j) J ?_ (fun j _ l _ e => cancel_phase hp hm hmp (hs j l e)) hr
  have hbN : b ≤ N := (show b ≤ 5^t*b by simpa using Lift.width_mono b (Nat.zero_le t)).trans hN
  let v : Fin (b^n) := ⟨0,by positivity⟩
  let i := embed N ((gridNum n b).symm v)
  let Q := B^((b^n)^t)
  let ρ := (m:ℝ)/p
  have hroot (j) :
      radixPoint n N b Q p (m * f j) i = Int.fract (ρ * (f j:ℝ)) := by
    unfold i ρ
    rw [radixPoint, radixFreq_embed hbN v, Int.cast_mul, Int.cast_natCast,
      show v.val = 0 from rfl, pow_zero]
    congr 1
    ring
  have hrec : ∀ j ∈ J, ∀ l ∈ J, ⌊(B:ℝ)^H*Int.fract (ρ*(f j:ℝ))⌋ =
      ⌊(B:ℝ)^H*Int.fract (ρ*(f l:ℝ))⌋ := by
    intro j hj l hlj
    rw [← hroot j, ← hroot l]
    exact congrFun (fullLabel_eq (hr j hj l hlj) [] (Nat.zero_le t)) i
  obtain ⟨x,y,hxy⟩ := Stair.collinear hk (bin_large hk hb hB (by omega : 2 ≤ H))
    hl hu a d hf (by omega : 1 < J.card) hrec
  refine ⟨(m:ℝ)*x, (m:ℝ)*y, ?_⟩
  intro j hj
  rw [Int.cast_mul, Int.cast_natCast, hxy j hj, mul_add, mul_assoc]


/-- A floor path with a slope of at least one and span less than the modulus
has distinct residues. -/
theorem floor_separated (a d : ℝ) (f : Fin k → ℤ)
    (hf : ∀ j, f j = ⌊a+d*(j.val:ℝ)⌋)
    (hd : 1 ≤ d) (hp : d*(k:ℝ)+1 ≤ p) :
    ∀ j l, j ≠ l → f j%p ≠ f l%p := by
  have hlt (j l : Fin k) (hjl : j < l) : f j%p ≠ f l%p := by
    have h1 : (j.val:ℝ)+1 ≤ l.val := by exact_mod_cast (show j.val+1 ≤ l.val from hjl)
    have h2 : (l.val:ℝ) < k := by exact_mod_cast l.isLt
    have hd0 : 0 < d := by linarith
    have he : 0 < f l - f j := by
      rw [hf l, hf j]
      have h : (0:ℝ) < (⌊a+d*(l.val:ℝ)⌋:ℝ) - (⌊a+d*(j.val:ℝ)⌋:ℝ) := by
        linarith [Int.floor_le (a+d*(j.val:ℝ)), Int.lt_floor_add_one (a+d*(l.val:ℝ)),
          mul_le_mul_of_nonneg_left h1 hd0.le]
      exact_mod_cast h
    have he' : f l - f j < p := by
      rw [hf l, hf j]
      have h : (⌊a+d*(l.val:ℝ)⌋:ℝ) - (⌊a+d*(j.val:ℝ)⌋:ℝ) < p := by
        linarith [Int.floor_le (a+d*(l.val:ℝ)), Int.lt_floor_add_one (a+d*(j.val:ℝ)),
          mul_lt_mul_of_pos_left h2 hd0, show 0 ≤ d * (j.val:ℝ) by positivity]
      exact_mod_cast h
    intro eq
    have heq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq.symm
    rw [Int.emod_eq_of_lt he.le he'] at heq
    exact he.ne' heq
  intro j l hjl
  rcases lt_or_gt_of_ne hjl with h | h
  · exact hlt j l h
  · exact (hlt l j h).symm

end Scales.Convolution
