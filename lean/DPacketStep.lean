import DPacketGood

/-! The first inequality of (7), uniformly for every fixed input. -/
noncomputable section
namespace Scales.Double.Delete
open Finset Function
open scoped Classical BigOperators

variable {I G : Type} [DecidableEq I] [AddCommGroup G] [DecidableEq G]
  [Fintype G] [Fintype I] {k H R : ℕ} {η δ : ℝ} {D : (I → G) → Finset G}
  {S : Finset I} {i : I}

theorem miss_and_le {X : Type} [Fintype X] {P Q : X → Prop} {u v : ℝ}
    (h : miss P ≤ u) (h' : miss Q ≤ v) : miss (fun x => P x ∧ Q x) ≤ u+v :=
  (miss_and _ _).trans (add_le_add h h')

theorem requirements_bound (h : Stable D k) (hr : ∀ t, (D t).card ≤ R) (hη : 0 < η)
    (hi : i ∈ S) (t : I → G)
    (hc : ∀ u, miss (fun A : Offsets I G k H =>
      Good D A (cost R k) η (S.erase i) u) ≤ δ) :
    miss (fun A : Offsets I G k H => Requirements D A (cost R k) η S i t
      (Good D A (cost R k) η (S.erase i))) ≤
      200 * (ell k H : ℝ)^S.card * (1/2)^H + ((ell k H : ℝ)^3 + ell k H / η)*δ := by
  have hs := miss_markov
    (fun (A : Offsets I G k H) r => Relation D A (cost R k) S i t (t i) r)
    (show (0 : ℝ) < 1/100 by norm_num) (fun r => relation_bound h hr hi t (t i) r H)
  have ht := miss_markov
    (fun (A : Offsets I G k H) r => Relation D A (cost R k) S i t (t i+r) (-r))
    (show (0 : ℝ) < 1/100 by norm_num) (fun r => relation_bound h hr hi t (t i+r) (-r) H)
  have hf := miss_all
    (fun j (A : Offsets I G k H) =>
      Good D A (cost R k) η (S.erase i) (update t i (triple (A i) j)))
    (fun j => child_bound t (fun a => triple a j) hc)
  have hu := miss_markov
    (fun (A : Offsets I G k H) r => ∀ j,
      Good D A (cost R k) η (S.erase i) (update t i (r + entry (A i) j)))
    hη (fun r => miss_all
      (fun j (A : Offsets I G k H) =>
        Good D A (cost R k) η (S.erase i) (update t i (r + entry (A i) j)))
      (fun j => child_bound t (fun a => r + entry a j) hc))
  refine (miss_and_le hs (miss_and_le ht (miss_and_le hf hu))).trans_eq ?_
  rw [card_slot,card_triple,Nat.cast_pow]
  ring

theorem good_step (h : Stable D k) (hr : ∀ t, (D t).card ≤ R) (hη : 0 < η)
    (S : Finset I) (t : I → G)
    (hc : ∀ i ∈ S, ∀ u, miss (fun A : Offsets I G k H =>
      Good D A (cost R k) η (S.erase i) u) ≤ δ) :
    miss (fun A : Offsets I G k H => Good D A (cost R k) η S t) ≤
      200 * S.card * (ell k H : ℝ)^S.card * (1/2)^H +
        S.card * ((ell k H : ℝ)^3 + ell k H / η)*δ := by
  have hh := miss_forall S
    (fun i (A : Offsets I G k H) => Requirements D A (cost R k) η S i t
      (Good D A (cost R k) η (S.erase i)))
    (fun i hi => requirements_bound h hr hη hi t (hc i hi))
  refine le_trans ?_ (hh.trans_eq ?_)
  · apply le_of_eq
    exact miss_congr fun A => by rw [Good]
  · ring

end Scales.Double.Delete
