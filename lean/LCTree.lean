import LCPath

/-! All records over all paths. The estimate is uniform in the sizes
of every measurement kernel. -/
noncomputable section
namespace Scales.Convolution.Carry
open Finset
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {b : I → ℕ}

open Pinning
variable {A X : Type} {B H t : ℕ}

abbrev Path (A : Type) (t : ℕ) := {p : List A // p.length ≤ t}

def name (p : Path A t) (i : Fin (t+1)) := p.val[i.val]?

theorem name_inj : Function.Injective (name (A:=A) (t:=t)) := by
  intro p q h
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < t+1
  · exact congrFun h ⟨i,hi⟩
  · rw [List.getElem?_eq_none (show p.val.length ≤ i from p.property.trans (by omega)),
        List.getElem?_eq_none (show q.val.length ≤ i from q.property.trans (by omega))]

variable [Fintype A]
theorem path_card [Fintype (Path A t)] :
    Fintype.card (Path A t) ≤ (Fintype.card A+1)^(t+1) := by
  have h := Fintype.card_le_of_injective _ (name_inj (A:=A) (t:=t))
  simpa only [Fintype.card_fun,Fintype.card_option,Fintype.card_fin] using h

def scale (G : Type) [Fintype G] (k B H t : ℕ) :=
  k + Fintype.card G * types t + 2 + B^H

omit [Fintype A] in
theorem branch_coded (hk : 2 ≤ k) (hB : 0 < B) (H : ℕ) (e : Fin k → ℤ)
    (he : ∀ j, |e j| ≤ (k:ℤ)) (y : X → Fin k → G → ℝ)
    (hy : ∀ x, Representation (root G e) two (y x))
    (T : ℕ → A → G → ℤ) (p : Path A t) :
    Coded (fun x (j : Fin k) => fullLabel B H t T (y x j) p)
      (scale G k B H t ^ (16^(t+3)*(Fintype.card G * types t))) := by
  let M := scale G k B H t
  have hm : 2 ≤ M := by unfold M scale;omega
  have h₁ : k ≤ M := by unfold M scale;omega
  have h₂ : M ≤ M^16 := Nat.le_self_pow (by decide) _
  have h₃ : B^H ≤ M := by unfold M scale;omega
  have h₄ : Fintype.card G * types t ≤ M := by unfold M scale;omega
  have h₅ : k^2 ≤ M^16 := (Nat.pow_le_pow_left h₁ _).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  have hP : Small (root G e) two (M^16) :=
    fun a ha j x => (small_root (G:=G) hk e he a ha j x).trans (Int.ofNat_le.mpr h₅)
  have hlen : (kernels T p.val).length ≤ t := (kernels_length _ _).le.trans p.property
  have h := code_path (kernels T p.val) y (s:=0) (by simpa using hlen)
    (by simp) root_card (hm.trans h₂) (h₁.trans h₂) (h₃.trans h₂) hB (h₄.trans h₂) hP hy
  simp only [kernels_walk] at h
  rw [← pow_mul, ← mul_assoc] at h
  exact h.mono (Nat.pow_le_pow_right (show 0 < M by omega)
    (Nat.mul_le_mul_right _ (allowance_le hlen)))

theorem all_coded (hk : 2 ≤ k) (hB : 0 < B) (H t : ℕ) (e : Fin k → ℤ)
    (he : ∀ j, |e j| ≤ (k:ℤ)) (y : X → Fin k → G → ℝ)
    (hy : ∀ x, Representation (root G e) two (y x))
    (T : ℕ → A → G → ℤ) :
    Coded (fun x j => fullLabel B H t T (y x j))
      (cost k (Fintype.card G) B H (Fintype.card A) t) := by
  let _ : Fintype (Path A t) := Fintype.ofInjective name name_inj
  have h := Coded.pi (f:=fun x (p : Path A t) (j : Fin k) => fullLabel B H t T (y x j) p)
     (fun p => branch_coded hk hB H e he y hy T p)
  have hs : 0 < scale G k B H t := by unfold scale;omega
  refine (h.determines (fun x y hxy => funext fun j => funext fun p =>
    congrFun (congrFun hxy p) j)).mono ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hs (Nat.mul_le_mul_left _ path_card)


end Scales.Convolution.Carry
