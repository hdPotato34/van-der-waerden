import DScheduleBounds
import DScheduleRun
import DInitial

/-! Concrete stage and schedule bounds. -/
noncomputable section
namespace Scales.Double.Schedule
open Scales.Upper Real Finset Transport Transport.Walk Transfer
open scoped BigOperators Classical

open Delete
namespace Parameters
variable {n p k H i s b r : ℕ} {a M α : ℝ}

variable {u : Frame n} [Fact p.Prime]

theorem row_size (n r k H : ℕ) : Fintype.card (Initial.Row n r k H) = r*Delete.ell k H ^ n := by
  simp only [Initial.Row,card_position,Fintype.card_fin]

omit [Fact p.Prime] in
theorem task_size (C : Menu (Fin n) (ZMod p))
    (hc : ∀ i, (C i).card ≤ n*u.G) : (Fintype.card ↥(keys C):ℝ) ≤ u.X := by
  rw [Fintype.card_coe,card_keys]
  apply u.count_le
  calc
    _ ≤ ∏ _i : Fin n, (1+(n+2)*u.G) := by
      apply prod_le_prod
      intro j _
      exact Nat.add_le_add_left ((hc j).trans (Nat.mul_le_mul_right _ (by omega))) _
    _ = _ := by simp

theorem Packet.stages (h : Packet u r k H) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Initial.Stages n p r k H u.G (u.level 0) u.X u.D u.γ u.η := by
  let : NeZero n := ⟨by omega⟩
  intro d hb he C hc
  let : Nonempty ↥(keys C) := Initial.keys_nonempty C
  apply Frame.make_stage (b:=baseCount r k)
  refine ⟨task_size C hc,?_,h.ell,he,?_,?_,h.base⟩
  · rw [row_size]
    exact h.rows
  · change d.b^2 = _
    rw [hb,baseCount_cast]
  · unfold baseCount
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem Packet.records (h : Packet u r k H) {B : ℝ} (hb : 1 ≤ B) (hbs : B ≤ u.S) :
    (↑(r*Delete.ell k H^n:ℕ):ℝ)*(B+1) ≤ u.level 0 := by
  have hs := u.S0
  have hl := u.c2
  have hb' : B+1 ≤ u.S^2 := by nlinarith
  have hr := h.rows
  calc
    _ ≤ u.S*u.S^2 := by gcongr
    _ ≤ _ := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ u.S1 (by decide : 2+1 ≤ (4:ℕ)+30*0)

omit [Fact p.Prime] in
theorem Packet.bounds (h : Packet u r k H) {B X : ℝ}
    (hr : 1 ≤ r) (hb : 1 ≤ B) (hbs : B ≤ u.S)
    (he : 0 < u.η) (he' : u.η ≤ 1)
    (hd : 2*(n:ℝ)*r/((k:ℝ)+1) ≤ α/8)
    (hl : ((n:ℝ)+2) * Initial.penalty n (n+1) * u.γ ≤ α/4)
    (hu : u.D^(n+4) ≤ X) (hp : X ≤ log p) :
    Initial.Bounds n p r k H u.G α B (u.level 0) u.X u.D u.γ u.η X := by
  exact ⟨hr,hb,hbs.trans (u.level_min _),h.records hb hbs,he,he',u.positive.le,h.chance,
    hd,hl,u.c2.trans (u.SX.trans (u.XF.trans u.FD)),hu.trans hp,
    (pow_le_pow_right₀ u.D1 (by omega : n+1 ≤ n+4)).trans hu,enough h.rank⟩

#print axioms Packet.stages
#print axioms Packet.bounds
end Parameters
end Scales.Double.Schedule
