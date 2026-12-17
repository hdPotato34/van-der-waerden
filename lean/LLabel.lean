import LBranch

/-! The label is the vector of records at bounded paths. -/

noncomputable section
namespace Scales.Convolution

variable {G A : Type} [AddCommGroup G] [Fintype G]

def fullLabel (B H t : ℕ) (T : ℕ → A → G → ℤ) (x : G → ℝ)
    (p : {p : List A // p.length ≤ t}) : G → ℤ := record B H (branch T x p.val)

theorem fullLabel_eq {B H t : ℕ} {T : ℕ → A → G → ℤ} {x y : G → ℝ}
    (h : fullLabel B H t T x = fullLabel B H t T y) (p : List A) (hp : p.length ≤ t) :
    record B H (branch T x p) = record B H (branch T y p) :=
  congrFun h ⟨p,hp⟩

end Scales.Convolution
