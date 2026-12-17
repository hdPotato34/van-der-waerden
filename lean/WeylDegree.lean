import WeylDifference

/-! Track a specified leading coefficient through finite differences.
The coefficient is allowed to vanish, including at shift zero. -/

namespace Scales.Upper.Weyl

def Leading : ℕ → (ℕ → ℝ) → ℝ → Prop
  | 0, P, θ => ∀ n, P n = θ
  | k+1, P, θ => ∀ h, Leading k (diff P h) (θ*(k+1 : ℕ)*h)

namespace Leading
variable {k : ℕ} {P Q : ℕ → ℝ} {θ φ : ℝ}

theorem shift (hp : Leading k P θ) (a : ℕ) : Leading k (fun n => P (n+a)) θ := by
  induction k generalizing P θ with
  | zero => exact fun n => hp (n+a)
  | succ k ih =>
    intro h
    have he : diff (fun n => P (n+a)) h = fun n => diff P h (n+a) := by
      funext n
      simp only [diff, show n+h+a = n+a+h by omega]
    rw [he]
    exact ih (hp h)

theorem scale (hp : Leading k P θ) (c : ℝ) : Leading k (fun n => c*P n) (c*θ) := by
  induction k generalizing P θ with
  | zero => exact fun n => congrArg (c * ·) (hp n)
  | succ k ih =>
    intro h
    have he : diff (fun n => c*P n) h = fun n => c*diff P h n := by
      funext n
      simp only [diff,mul_sub]
    rw [he, mul_assoc c, mul_assoc c]
    exact ih (hp h)

theorem add (hp : Leading k P θ) (hq : Leading k Q φ) :
    Leading k (fun n => P n + Q n) (θ + φ) := by
  induction k generalizing P Q θ φ with
  | zero => exact fun n => congrArg₂ (· + ·) (hp n) (hq n)
  | succ k ih =>
    intro h
    have he : diff (fun n => P n + Q n) h = fun n => diff P h n + diff Q h n := by
      funext n
      simp only [diff,add_sub_add_comm]
    rw [he, add_mul, add_mul]
    exact ih (hp h) (hq h)

theorem mul_var (hp : Leading k P θ) : Leading (k+1) (fun n => (n : ℝ)*P n) θ := by
  induction k generalizing P θ with
  | zero =>
    intro h n
    change (n+h : ℕ) * P (n+h) - (n : ℝ)*P n = _
    rw [hp _, hp _]
    push_cast
    ring
  | succ k ih =>
    intro h
    have he : diff (fun n => (n : ℝ)*P n) h =
        fun n : ℕ => (n : ℝ)*diff P h n + (h : ℝ)*P (n+h) := by
      funext n
      unfold diff
      push_cast
      ring
    have hh := (ih (hp h)).add ((hp.shift h).scale h)
    rw [he]
    convert hh using 1
    push_cast
    ring

theorem monomial (θ : ℝ) (k : ℕ) : Leading k (fun n => θ*(n:ℝ)^k) θ := by
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    convert ih.mul_var using 1
    funext n
    ring

theorem linear (hp : Leading 1 P θ) (N : ℕ) : |θ - round θ| * ‖expSum P N‖ ≤ 1 := by
  apply affine
  intro n
  have h : P (n+1) - P n = θ := by simpa [diff] using hp 1 n
  linarith

end Leading

#print axioms Leading.monomial
#print axioms Leading.linear

end Scales.Upper.Weyl
