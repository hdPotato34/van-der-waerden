import DTransferPatch

/-!
# Representing the reference region in field coordinates
-/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Records Transport Transport.Walk Scales.Upper
open scoped Classical BigOperators
local notation "BBox" => Scales.Upper.Boxes.Box

variable {n p N U W : ℕ} [Fact p.Prime] [NeZero N] [NeZero U] {R : Type}
local notation "F" => ZMod p

namespace Ref

def whole (n : ℕ) (hNp : N ≤ p) : BBox (Fin n) p :=
  ⟨fun _ => 0, 1, fun _ => N, by decide, fun _ => NeZero.pos N,
    fun _ _ hj => by simpa using hj.trans_le hNp⟩

def region (p : ℕ) (D : Finset (Index N n)) (x : Fin n → ZMod p) :=
  ∃ z ∈ D, coords p z = x

omit [Fact p.Prime] in
theorem coords_inj (hNp : N ≤ p) : Function.Injective (coords (N:=N) (n:=n) p) := by
  intro a b h
  funext i
  have he := congrArg ZMod.val (congrFun h i)
  simp only [coords,ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans_le hNp)] at he
  exact ZMod.val_injective N he

theorem dense_whole (hNp : N ≤ p) (D : Finset (Index N n)) {δ : ℝ}
    (hd : δ ≤ density D) : Dense (whole n hNp) (region p D) δ := by
  have hs : D.image (coords p) ⊆ (whole n hNp).points.filter (region p D) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨(whole n hNp).mem_points.mpr ?_,⟨z,hz,rfl⟩⟩
    intro i
    exact ⟨(z i).val,ZMod.val_lt _,by simp [coords,whole]⟩
  have he : (whole n hNp).points.card = Fintype.card (Index N n) := by
    rw [Boxes.Box.card_points]
    simp [whole,Index,ZMod.card]
  unfold Records.Dense
  rw [he]
  apply le_trans ((le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card (Index N n))).mp hd)
  rw [← card_image_of_injective D (coords_inj hNp)]
  exact Nat.cast_le.mpr (card_le_card hs)

variable (C : BBox (Fin n) p)
abbrev Seed (C : BBox (Fin n) p) := ∀ i, ZMod (C.m i)

instance seed_ne (i : Fin n) : NeZero (C.m i) := ⟨(C.hm i).ne'⟩

def sample (N : ℕ) (ω : Seed C) : Index N n :=
  fun i => ((C.r i + C.v * (ω i).val : ℕ) : ZMod N)

omit [Fact p.Prime] in
theorem sample_coord {e : ℕ} {hNp : N ≤ p} (hs : C.Step (whole n hNp) e)
    (ω : Seed C) :
    coords p (sample C N ω) = C.point (fun i => (ω i).val) := by
  funext i
  obtain ⟨_,he,a,ha⟩ := hs
  have hi : C.r i + C.v * (ω i).val < N := by
    rw [(ha i).1,he]
    simpa [whole] using (ha i).2 _ (ZMod.val_lt (ω i))
  simp only [coords,sample,Boxes.Box.point,ZMod.val_natCast_of_lt hi]

theorem sample_surj {e : ℕ} {hNp : N ≤ p} (hs : C.Step (whole n hNp) e)
    (x : Fin n → F) (hx : x ∈ C.points) : ∃ ω : Seed C, coords p (sample C N ω) = x := by
  obtain ⟨k,hk,rfl⟩ := C.mem_carrier.mp (C.mem_points.mp hx)
  refine ⟨fun i => (k i : ZMod (C.m i)),?_⟩
  rw [sample_coord C hs]
  simp only [ZMod.val_natCast_of_lt (hk _)]

theorem sample_card : Fintype.card (Seed C) = C.points.card := by
  rw [Boxes.Box.card_points]
  simp only [Seed, Fintype.card_pi, ZMod.card]

theorem sample_mass {e : ℕ} {hNp : N ≤ p} (hs : C.Step (whole n hNp) e)
    {D : Domain (Fin n) p} {β : ℝ} (hd : Dense C D β) :
    β ≤ 𝔼 ω : Seed C, bit (D (coords p (sample C N ω))) := by
  let A := univ.filter (fun ω : Seed C => D (coords p (sample C N ω)))
  have hs' : C.points.filter D ⊆ A.image (fun ω => coords p (sample C N ω)) := by
    intro x hx
    obtain ⟨hxc,hxd⟩ := mem_filter.mp hx
    obtain ⟨ω,rfl⟩ := sample_surj C hs x hxc
    exact mem_image.mpr ⟨ω,mem_filter.mpr ⟨mem_univ _,hxd⟩,rfl⟩
  have he (ω : Seed C) : D (coords p (sample C N ω)) ↔ ω ∈ A := by simp [A]
  simp_rw [he, mean_mem, density]
  rw [sample_card, le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr C.points_nonempty))]
  exact le_trans hd (Nat.cast_le.mpr ((card_le_card hs').trans card_image_le))

end Ref
end Scales.Double.Transfer
