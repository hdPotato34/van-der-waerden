import PackingStep

/-! After 2t disjoint expansions there would be more integer vectors
than the containing box can hold. -/

noncomputable section
namespace Scales.Upper.Return

def Detects (k t R B H : ℕ) : Prop :=
  ∀ (β : Fin t → ℝ) (N : ℕ), H ≤ N → ¬ hit k N R β →
    ∃ a : Fin t → ℤ, small B a ∧
      (∀ b : ℤ, 1/(8*(N:ℝ)^k) ≤ |dot a β - b|) ∧
      ∃ l : ℕ, 1 ≤ l ∧ l ≤ H ∧ near ((l:ℝ)*dot a β) (H / (N:ℝ)^k)

def budget (J Q H : ℕ) := 32*J*(2*Q*H)

variable {k t R B H J Q : ℕ}

private lemma exceed (ht : 1 ≤ t) (hB : 1 ≤ B) (hQ : 8*t*B = Q) :
    (2*(2*t*(Q*B))+1)^t < Q^(2*t) := by
  subst Q
  rw [pow_mul]
  apply Nat.pow_lt_pow_left _ (by omega)
  have h : 1 ≤ t^2 * B^2 := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith only [h]

theorem expand (hk : 1 ≤ k) (ht : 1 ≤ t) (hB : 1 ≤ B) (hH : 1 ≤ H)
    (hQ : 8*t*B = Q) (hJ : (4*t*(2*t*(Q*B)))^t = J)
    (hd : Detects k t R B H) (r : ℕ) (m : ℕ) (hm : m+r=2*t)
    (β : Fin t → ℝ) {ι : Type} [Fintype ι] (hc : Fintype.card ι = Q^m)
    (u : ι → Fin t → ℤ) (hi : Function.Injective u) (hs : ∀ x, small (m*(Q*B)) (u x))
    (hn : ∀ x, near (dot (u x) β) (1 / (((budget J Q H)^r:ℕ):ℝ)^k)) :
    hit k (budget J Q H ^ r) R β := by
  have hq : 1 ≤ Q := by rw [← hQ]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hjp : 1 ≤ J := by rw [← hJ]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  induction r generalizing m β ι with
  | zero =>
    have hu := box u hi hs
    rw [hc, show m = 2*t by omega] at hu
    exact False.elim ((exceed ht hB hQ).not_ge hu)
  | succ r ih =>
    let M := budget J Q H ^ r
    let N := 2*Q*H*M
    have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by unfold M budget; positivity)
    have hNH : H ≤ N := calc
      H ≤ 2*Q*H := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ N := Nat.le_mul_of_pos_right _ hM
    have hN := hH.trans hNH
    have hb : budget J Q H ^ (r+1) = 32*J*N := by
      rw [pow_succ']
      exact mul_assoc _ _ _
    rw [hb] at hn ⊢
    obtain ⟨j,hj,hj',z,y,hy,hy'⟩ := flatten ht (B:=2*t*(Q*B))
      (Nat.one_le_iff_ne_zero.mpr (by positivity)) β
    rw [hJ] at hj'
    apply hit.back (j:=j) (N:=N) _ hj (Nat.mul_le_mul_right _ (by omega : j ≤ 32*J))
    by_contra hh
    obtain ⟨a,ha,hsep,l,hl,hl',hnear⟩ := hd _ _ hNH hh
    have hold (x : ι) : |dot (u x) y| ≤ (j:ℝ) * (1 / (((32*J*N:ℕ):ℝ)^k)) := by
      apply hy' _ _ _ (hn x)
      intro i
      exact (hs x i).trans (by exact_mod_cast Nat.mul_le_mul_right (Q*B) (by omega : m ≤ 2*t))
    have hnew := separation hk hN hj hj' hy hsep
    have hinj := disjoint (Q:=Q) hi hold hnew
    apply hh
    apply hit.back (j:=l) (N:=M) _ hl
      (Nat.mul_le_mul_right _ (hl'.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*Q))))
    refine ih (m+1) (by omega) _ (ι:=ι × Fin Q) ?_
      (fun w => shift a (u w.1) w.2.val) hinj ?_ ?_
    · rw [Fintype.card_prod, hc, Fintype.card_fin, pow_succ]
    · intro w
      rw [add_mul, one_mul]
      exact ha.shift (hs _) w.2.isLt.le
    · intro w
      exact preserve hk hq hH hM hl' w.2 rfl hnear (shrink hj' hjp hN (hn _))

def size (t B H : ℕ) :=
  let Q := 8*t*B
  let J := (4*t*(2*t*(Q*B)))^t
  budget J Q H ^ (2*t)

theorem hit_of_detects (hk : 1 ≤ k) (ht : 1 ≤ t) (hB : 1 ≤ B) (hH : 1 ≤ H)
    (hd : Detects k t R B H) (β : Fin t → ℝ) :
    hit k (size t B H) R β := by
  apply expand hk ht hB hH rfl rfl hd (2*t) 0 (by simp) β
    (ι:=Unit) (by simp) (fun _ _ => 0)
  · intro x y _
    exact Subsingleton.elim _ _
  · intro x i
    simp
  · intro x
    refine ⟨0,?_⟩
    simp only [dot, Int.cast_zero, zero_mul, Finset.sum_const_zero, sub_zero, abs_zero]
    positivity

#print axioms expand
#print axioms hit_of_detects
end Scales.Upper.Return
