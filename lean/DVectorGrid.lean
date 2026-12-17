import DVectorArray
import DVectorFreeze
import DGridTable

/-! The numerical constants fit the original side length. Each grid cell
uses one vector of a quantized outputs, with at most 8/η bins per output. -/
noncomputable section
namespace Scales.Double.VectorGrid
open Grid Real Finset Scales.Upper.CubeDefs
open scoped BigOperators Classical

variable {s a : ℕ} {G U : Type} [AddCommGroup G] [AddCommGroup U]
  [Fintype G] [Fintype U] {B : Fin s → Type} [∀ i, Fintype (B i)] {M η : ℝ}

def side (M η : ℝ) := ⌈8*M/η^2⌉₊
def bins (η : ℝ) := ⌈15/(2*η)⌉₊
abbrev Label (a : ℕ) (η : ℝ) := Fin a → Fin (bins η + 1)

theorem side_spec (hm : 1 ≤ M) (he : 0 < η) :
    1 ≤ side M η ∧ 8*M ≤ side M η*η^2 := by
  have hm0 : 0 < M := by linarith
  have h : 8*M/η^2 ≤ side M η := Nat.le_ceil _
  exact ⟨Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) h),
    (div_le_iff₀ (by positivity)).mp h⟩

theorem bins_spec (he : 0 < η) :
    0 < bins η ∧ 1/(bins η:ℝ) ≤ 2*η/15 := by
  have h : 15/(2*η) ≤ bins η := Nat.le_ceil _
  have h0 : 0 < (bins η:ℝ) := lt_of_lt_of_le (by positivity) h
  refine ⟨Nat.cast_pos.mp h0,?_⟩
  rw [div_le_div_iff₀ h0 (by norm_num),one_mul,mul_comm]
  exact (div_le_iff₀ (by positivity)).mp h

theorem label_size (a : ℕ) (he : 0 < η) (he' : η ≤ 1/4) :
    log (Fintype.card (Label a η)) ≤ a * log (8/η) := by
  unfold Label
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,log_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply log_le_log (by positivity)
  rw [Nat.cast_add,Nat.cast_one]
  have h : (bins η:ℝ) < 15/(2*η)+1 := Nat.ceil_lt_add_one (by positivity)
  apply le_trans (add_le_add h.le le_rfl)
  field_simp
  linarith

theorem grid (hs : 1 ≤ s) (ha : 1 ≤ a) (hm : 1 ≤ M) (he : 0 < η) (he' : η ≤ 1/4)
    (Y : ∀ i, G → U → B i) (v : Fin s → G → U)
    (hy : ∀ i x u z, Y i (x+z) (u+v i z) = Y i x u)
    (hb : ∑ i, log (Fintype.card (B i)) ≤ M)
    (T : (∀ i, B i) → Fin a → ℝ) (hT : ∀ w j, 0 ≤ T w j ∧ T w j ≤ 1) :
    ∃ (i : Cell s (side M η)) (φ : G → Cell s (side M η) → Label a η)
      (d : (Cell s (side M η) → Label a η) → Fin a → ℝ),
      (∀ w j, 0 ≤ d w j ∧ d w j ≤ 1) ∧ (∀ x, φ x i = φ 0 i) ∧
      (𝔼 x, 𝔼 h : Fin s → G,
        ‖target Y T x - d (fun l => φ (x + offset h (active i l)) l)‖) ≤ η := by
  obtain ⟨hq,hsize⟩ := side_spec hm he
  obtain ⟨hn,hres⟩ := bins_spec he
  let label := fun x j => bin (bins η) (target Y T x j)
  let decode := fun (w : Label a η) j => value (bins η) (w j)
  obtain ⟨i,D,hd,hs',hav⟩ := choose_cell hs ha hq hsize he he' Y v hy hb T hT label decode
    (fun x j => (value_error hn (target_bounds Y T hT x j)).trans hres)
  exact ⟨i,freeze i (target Y T) label D hd hs' hav⟩

#print axioms grid
end Scales.Double.VectorGrid
