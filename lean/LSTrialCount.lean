import LSTrial
import LNStairCost
import Mathlib.Data.Fintype.Pi

/-! Counting nearby tests. The block fixes every letter from level u+2 on.
For the earlier coordinates we encode a witness padded to length K (u+3).
-/
noncomputable section
namespace Scales.Convolution
open Num Finset
open scoped Classical

variable {β : ℕ → Type} {W : ∀ j, ℤ → β j} {active : ℕ → ℕ → Prop}

def BandCodes (W : ∀ j, ℤ → β j) : Prop :=
  ∀ j, 65536 ≤ j → ∀ k, 2 ≤ k →
    Pinning.Coded (fun a : ℤ × ℕ => fun i : Fin k =>
      W j (a.1+(i.val:ℤ)*(a.2:ℤ))) (stairCost j k)

namespace Trial

private abbrev Levels (u : ℕ) := ↥(Icc 65536 (u+1))
private abbrev Package (u : ℕ) := ∀ j : Levels u, Fin (stairCost j.val (K (u+3)))

private theorem packages (u : ℕ) :
    Fintype.card ((Fin (u+1) × Fin (K (u+3)+1)) × Package u) = testCost u := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_pi,testCost]
  simp only [Fintype.card_fin]
  exact congrArg (fun z => (u+1)*(K (u+3)+1)*z) (prod_coe_sort
    (Icc 65536 (u+1)) (fun j => stairCost j (K (u+3))))

private theorem packages_code (hc : BandCodes W) (u : ℕ) :
    ∃ enc : ℤ × ℕ → Package u, ∀ a b, enc a = enc b →
      ∀ j ∈ Icc 65536 (u+1), ∀ i : Fin (K (u+3)),
        bandWord W _ a.1 a.2 i j = bandWord W _ b.1 b.2 i j := by
  have hk : 2 ≤ K (u+3) := Nat.le_self_pow (by positivity : 6*(u+3)^8 ≠ 0) 2
  have h := fun j : Levels u => hc j.val (mem_Icc.mp j.property).1 (K (u+3)) hk
  unfold Pinning.Coded at h
  choose f hf using h
  refine ⟨fun a j => f j a,?_⟩
  intro a b he j hj i
  exact congrFun (hf ⟨j,hj⟩ a b (congrFun he ⟨j,hj⟩)) i

private theorem count_codes {X : Type} {u : ℕ} (S : Finset X)
    (level len : X → ℕ) (c : X → Package u)
    (hl : ∀ d ∈ S, level d ≤ u) (hr : ∀ d ∈ S, len d ≤ K (u+3))
    (hi : ∀ d ∈ S, ∀ e ∈ S, level d = level e → len d = len e → c d = c e → d = e) :
    S.card ≤ testCost u := by
  let g : ↥S → (Fin (u+1) × Fin (K (u+3)+1)) × Package u :=
    fun d => ((⟨level d, Nat.lt_succ_of_le (hl d d.property)⟩,
       ⟨len d,Nat.lt_succ_of_le (hr d d.property)⟩), c d)
  have hg : Function.Injective g := by
    intro d e he
    obtain ⟨he1,he2⟩ := Prod.mk.inj he
    obtain ⟨he3,he4⟩ := Prod.mk.inj he1
    exact Subtype.ext (hi d d.property e e.property (Fin.mk.inj he3) (Fin.mk.inj he4) he2)
  have hh := Fintype.card_le_of_injective g hg
  rwa [Fintype.card_coe,packages] at hh

theorem count_nearby (hc : BandCodes W)
    (hinit : ∀ j, j < 65536 → ∀ x y, W j x = W j y)
    (e : Trial W active) (S : Finset (Trial W active))
    (hs : ∀ d ∈ S, nearby Trial.u block e d) :
    S.card ≤ testCost e.u := by
  choose z hz using (choose_witness (W:=W) (active:=active))
  obtain ⟨enc,henc⟩ := packages_code hc e.u
  have hl (d) (h : d ∈ S) : d.u ≤ e.u := (hs d h).1
  have hr (d) (h : d ∈ S) : d.r ≤ K (e.u+3) :=
    d.hi.trans (K_mono (Nat.add_le_add_right (hl d h) 3))
  refine count_codes S Trial.u Trial.r (fun d => enc (z d)) hl hr ?_
  intro d hd f hf hu hlen hh
  refine same d f hu hlen ?_
  intro i l hil
  funext j
  by_cases hhigh : e.u+2 ≤ j
  · have h1 := nested e d (hl d hd) (hs d hd).2.2 (mem_block d i)
    have h2 := nested e f (hl f hf) (hs f hf).2.2 (mem_block f l)
    exact (h1 j hhigh).trans (h2 j hhigh).symm
  rw [hz d,hz f]
  by_cases hlow : j < 65536
  · exact hinit j hlow _ _
  have hj : j ∈ Icc 65536 (e.u+1) := mem_Icc.mpr ⟨by omega,by omega⟩
  have h := henc _ _ hh j hj (i.castLE (hr d hd))
  simp only [bandWord,Fin.val_castLE] at h ⊢
  rw [← hil]
  exact h

end Trial
end Scales.Convolution
