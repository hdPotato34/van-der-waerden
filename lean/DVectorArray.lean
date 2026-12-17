import DVectorPredict
import DGridArray

/-! Array of line observations, with potentially different alphabets on
the axes and a separate auxiliary group of arbitrary size. -/
noncomputable section
namespace Scales.Double.VectorGrid
open Grid Real Finset
open scoped BigOperators Classical

variable {s q a : ℕ} {G U : Type} [AddCommGroup G] [AddCommGroup U]
  {B : Fin s → Type}

abbrev ArrayOf (q : ℕ) (B : Fin s → Type) := ∀ i, Face q i → B i

def observe (Y : ∀ i, G → U → B i) (v : Fin s → G → U)
    (x : Nodes s q G × G) (u : U) : ArrayOf q B :=
  fun i l => Y i (x.2 + ∑ j, x.1 j.val (l j)) (u + ∑ j, v j.val (x.1 j.val (l j)))

def read (i : Cell s q) (w : ArrayOf q B) : ∀ k, B k :=
  fun k => w k (fun j => i j.val)

def displace (v : Fin s → G → U) (z : Nodes s q G) (i : Cell s q) :=
  ∑ k, v k (z k (i k))

private theorem splitSum (f : Fin s → G) (i : Fin s) :
    ∑ j, f j = (∑ j : {j : Fin s // j ≠ i}, f j.val) + f i := by
  rw [← sum_erase_add univ f (mem_univ i)]
  rw [sum_subtype (p := fun j => j ≠ i) _ (by simp) f]

theorem read_observe (Y : ∀ i, G → U → B i) (v : Fin s → G → U)
    (hy : ∀ i x u z, Y i (x+z) (u+v i z) = Y i x u)
    (i : Cell s q) (x : Nodes s q G × G) (u : U) :
    read i (observe Y v x u) = fun j => Y j (pt i x) (u + displace v x.1 i) := by
  funext j
  dsimp only [read,observe,pt,base,displace]
  rw [splitSum (fun k => x.1 k (i k)) j,splitSum (fun k => v k (x.1 k (i k))) j,
    ← add_assoc,← add_assoc,hy]

variable [∀ i, Fintype (B i)]

theorem array_log (q : ℕ) (B : Fin s → Type)
    [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] :
    log (Fintype.card (ArrayOf q B)) =
      (q:ℝ)^(s-1) * ∑ i, log (Fintype.card (B i)) := by
  have h (i : Fin s) : Fintype.card {j : Fin s // j ≠ i} = s-1 := by
    change Fintype.card {j : Fin s // ¬ j=i} = _
    rw [Fintype.card_subtype_compl (fun j : Fin s => j=i), Fintype.card_subtype_eq,
      Fintype.card_fin]
  unfold ArrayOf
  rw [Fintype.card_pi,Nat.cast_prod,Real.log_prod (fun _ _ => by positivity),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Face,Fintype.card_fun,Fintype.card_fin,h,Nat.cast_pow,log_pow]

theorem array_budget [∀ i, Nonempty (B i)] {η M : ℝ} (hs : 1 ≤ s)
    (hm : ∑ i, log (Fintype.card (B i)) ≤ M) (hq : 8*M ≤ q*η^2) :
    log (Fintype.card (ArrayOf q B)) ≤ Fintype.card (Cell s q) * η^2 / 8 := by
  rw [array_log,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  apply le_trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have hp : (q:ℝ)^s = (q:ℝ)^(s-1)*q := by rw [← pow_succ,Nat.sub_add_cancel hs]
  rw [hp]
  linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ (q:ℝ)^(s-1) by positivity)]

variable [Fintype U]

def target (Y : ∀ i, G → U → B i) (T : (∀ i, B i) → Fin a → ℝ) (x : G) (j : Fin a) :=
  𝔼 u, T (fun i => Y i x u) j

omit [∀ i, Fintype (B i)] [AddCommGroup G] in
theorem target_bounds (Y : ∀ i, G → U → B i) (T : (∀ i, B i) → Fin a → ℝ)
    (hT : ∀ w j, 0 ≤ T w j ∧ T w j ≤ 1) (x : G) (j : Fin a) :
    0 ≤ target Y T x j ∧ target Y T x j ≤ 1 :=
  ⟨expect_nonneg (fun _ _ => (hT _ _).1),expect_le univ_nonempty (fun _ _ => (hT _ _).2)⟩

theorem choose_cell [Fintype G] {C : Type} {M η : ℝ} (hs : 1 ≤ s) (ha : 1 ≤ a)
    (hq : 1 ≤ q) (hsize : 8*M ≤ q*η^2) (he : 0 < η) (he' : η ≤ 1/4)
    (Y : ∀ i, G → U → B i) (v : Fin s → G → U)
    (hy : ∀ i x u z, Y i (x+z) (u+v i z) = Y i x u)
    (hb : ∑ i, log (Fintype.card (B i)) ≤ M)
    (T : (∀ i, B i) → Fin a → ℝ) (hT : ∀ w j, 0 ≤ T w j ∧ T w j ≤ 1)
    (label : G → C) (decode : C → Fin a → ℝ)
    (hlabel : ∀ x j, |target Y T x j - decode (label x) j| ≤ 2*η/15) :
    ∃ (i : Cell s q) (D : Nodes s q G × G → Fin a → ℝ),
      (∀ x j, 0 ≤ D x j ∧ D x j ≤ 1) ∧
      (∀ x y, (∀ l, l ≠ i → label (pt l x) = label (pt l y)) → D x = D y) ∧
      (𝔼 x, ‖target Y T (pt i x) - D x‖) ≤ η := by
  let _ : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  let _ : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  let _ : ∀ i, Nonempty (B i) := fun i => ⟨Y i 0 0⟩
  apply predict (fun i j w => T (read i w) j) (fun _ _ _ => hT _ _) (observe Y v)
    (fun i x => target Y T (pt i x)) _ (fun l x => label (pt l x)) decode he he'
    (fun _ _ _ => hlabel _ _) (array_budget hs hb hsize)
  intro i x j
  unfold target
  exact Fintype.expect_equiv (Equiv.addRight (displace v x.1 i)) _ _ fun u => by
    rw [read_observe Y v hy]
    rfl

#print axioms choose_cell
end Scales.Double.VectorGrid
