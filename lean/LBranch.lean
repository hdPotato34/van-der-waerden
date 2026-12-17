import LBase

/-! Positions in the measurement tree. In a path the newest edge comes first. -/
noncomputable section
namespace Scales.Convolution

variable {G A : Type} [AddCommGroup G] [Fintype G]

def branch (T : ℕ → A → G → ℤ) (x : G → ℝ) : List A → G → ℝ
  | [] => x
  | a :: p => child (T p.length a) (branch T x p)

end Scales.Convolution
