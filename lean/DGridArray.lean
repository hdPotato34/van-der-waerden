import DGridPredict

/-! One letter per coordinate line on an s-dimensional grid. -/
noncomputable section
namespace Scales.Double.Grid
open Real Finset
open scoped BigOperators Classical

abbrev Cell (s q : ℕ) := Fin s → Fin q
abbrev Nodes (s q : ℕ) (G : Type) := Fin s → Fin q → G
abbrev Face {s : ℕ} (q : ℕ) (i : Fin s) := {j : Fin s // j ≠ i} → Fin q
abbrev Arrays (s q : ℕ) (B : Type) := ∀ i : Fin s, Face q i → B

variable {q s : ℕ} {G B : Type} [AddCommGroup G]

def base (z : Nodes s q G) (c : Cell s q) := ∑ i, z i (c i)
def pt (c : Cell s q) (a : Nodes s q G × G) := a.2 + base a.1 c
def step (v : Fin s → G → G) (z : Nodes s q G) (c : Cell s q) := ∑ i, v i (z i (c i))

def observed (Y : Fin s → G → G → B) (v : Fin s → G → G)
    (a : Nodes s q G × G) (u : G) : Arrays s q B :=
  fun i l => Y i (a.2 + ∑ j, a.1 j.val (l j)) (u + ∑ j, v j.val (a.1 j.val (l j)))

def readCell (c : Cell s q) (L : Arrays s q B) (i : Fin s) : B :=
  L i (fun j => c j.val)

private theorem splitSum (f : Fin s → G) (i : Fin s) :
    ∑ j, f j = (∑ j : {j : Fin s // j ≠ i}, f j.val) + f i := by
  rw [← sum_erase_add univ f (mem_univ i)]
  rw [sum_subtype (p := fun j => j ≠ i) _ (by simp) f]

lemma read_observed (Y : Fin s → G → G → B) (v : Fin s → G → G)
    (hy : ∀ i x u z, Y i (x+z) (u+v i z) = Y i x u)
    (c : Cell s q) (a : Nodes s q G × G) (u : G) :
    readCell c (observed Y v a u) =
      fun i => Y i (pt c a) (u + step v a.1 c) := by
  funext i
  dsimp only [readCell, observed, pt, base, step]
  rw [splitSum (fun j => a.1 j (c j)) i,
      splitSum (fun j => v j (a.1 j (c j))) i, ← add_assoc, ← add_assoc, hy]

lemma countArrays (s q : ℕ) (B : Type) [Fintype B] :
    Fintype.card (Arrays s q B) = (Fintype.card B ^ (q^(s-1)))^s := by
  have h (i : Fin s) : Fintype.card {j : Fin s // j ≠ i} = s - 1 := by
    change Fintype.card {j : Fin s // ¬ j=i} = _
    rw [Fintype.card_subtype_compl (fun j : Fin s => j=i), Fintype.card_subtype_eq, Fintype.card_fin]
  unfold Arrays Face
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, h, Fintype.card_fin, prod_const, card_univ]

theorem count_budget [Fintype B] (hs : 0 < s) (hq : 0 < q) {t : ℝ}
    (ht : (s:ℝ) * log (Fintype.card B) < q * t^2) :
    log (Fintype.card (Arrays s q B)) < Fintype.card (Cell s q) * t^2 := by
  rw [countArrays, Fintype.card_fun]
  simp only [Nat.cast_pow, log_pow, Fintype.card_fin]
  have he : (q:ℝ)^s = (q:ℝ)^(s-1) * q := by rw [← pow_succ, Nat.sub_add_cancel hs]
  rw [he]
  have ht' := mul_lt_mul_of_pos_left ht (show 0 < (q:ℝ)^(s-1) by positivity)
  linarith

variable [Fintype G] [Fintype B] [Nonempty B]

def target (Y : Fin s → G → G → B) (T : (Fin s → B) → ℝ) (x : G) :=
  𝔼 u, T (fun i => Y i x u)

lemma select (hs : 0 < s) (hq : 0 < q)
    (Y : Fin s → G → G → B) (v : Fin s → G → G)
    (hy : ∀ i x u z, Y i (x+z) (u+v i z) = Y i x u)
    (T : (Fin s → B) → ℝ) (hT : ∀ z, 0 ≤ T z ∧ T z ≤ 1)
    {C : Type} (label : G → C) (decode : C → ℝ) {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hlabel : ∀ x, |target Y T x - decode (label x)| ≤ t)
    (hlen : (s:ℝ) * log (Fintype.card B) < q * t^2) :
    ∃ (i : Cell s q) (D : Nodes s q G × G → ℝ), (∀ x, 0 ≤ D x ∧ D x ≤ 1) ∧
      (∀ x y, (∀ j, j ≠ i → label (pt j x) = label (pt j y)) → D x = D y) ∧
      (𝔼 x, |target Y T (pt i x) - D x|) ≤ 4*t := by
  apply predict (fun i a => T (readCell i a)) (fun _ _ => hT _) (observed Y v)
    (fun i x => target Y T (pt i x)) _ (fun j x => label (pt j x)) decode ht ht'
    (fun _ _ => hlabel _) (count_budget hs hq hlen)
  intro i a
  unfold target
  exact Fintype.expect_equiv (Equiv.addRight (step v a.1 i)) _ _ fun u => by
    rw [read_observed Y v hy]; rfl

#print axioms select
end Scales.Double.Grid
