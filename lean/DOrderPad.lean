import DOrderBox

/-! Re-encode one frozen box as a table with one fewer shift.
The flags at the singleton pure-shift addresses enforce the small index box. -/
noncomputable section
namespace Scales.Double.Order
open Scales.Upper Scales.Upper.CubeDefs Real Finset
open scoped BigOperators Classical

variable {p n W q : ℕ} {A : Type}
local notation "F" => ZMod p
abbrev Letter (A : Type) := A × A × A × Bool

def single (j : Fin n) : Vertex n := fun i => decide (i = j)

lemma offset_single {G : Type} [AddCommMonoid G] (h : Fin n → G) (j : Fin n) :
    offset h (single j) = h j := by simp [offset,single]

lemma origin_cons (n : ℕ) : Fin.cons false (origin n) = origin (n+1) := by
  funext i
  cases i using Fin.cases <;> simp [origin]

def unwrap (ω : Vertex n) (u : ZMod q) : ℕ := if ω = origin n then 0 else u.val

lemma unwrap_offset (h : Fin n → ZMod q) (ω : Vertex n) :
    unwrap ω (offset h ω) = (offset h ω).val := by
  by_cases e : ω = origin n
  · simp [e,unwrap,offset,origin]
  · simp [unwrap,e]

def pad (P : Table p (n+1) A) (o : Fin n → F)
    (v W q : ℕ) (z t : F) : Table q n (Letter A) where
  phi ω u :=
    let b := P.phi (Fin.cons false ω) (z + (offset o ω + (v:F)*u.val))
    (b,b,b,true)
  psi ω u :=
    let a := unwrap ω u
    let r := offset o ω + (v:F)*a
    (P.psi (Fin.cons false ω) r, P.phi (Fin.cons true ω) (z + (t + r)),
      P.psi (Fin.cons true ω) (t + r), decide (a < W))
  phi0 u := by
    dsimp
    simp only [origin_cons]
    rw [P.phi0 _, P.phi0 (_ + _)]
  psi0 u := by simp only [unwrap,ite_true]
  test l r :=
    if ∀ j, (r (single j)).2.2.2 = true then
      P.test (fun ω => if ω 0 then (r (Fin.tail ω)).2.1 else (l (Fin.tail ω)).1)
             (fun ω => if ω 0 then (r (Fin.tail ω)).2.2.1 else (r (Fin.tail ω)).1)
    else 0
  unit l r := by split; exact P.unit _ _; norm_num

def InBox (W : ℕ) (h : Fin n → ZMod q) : Prop := ∀ j, (h j).val < W
def push (q : ℕ) (i : Fin n → ZMod W) : Fin n → ZMod q := fun j => (i j).val

lemma pad_out (P : Table p (n+1) A) (o : Fin n → F) (v : ℕ) (z t : F)
    (x : ZMod q) (h : Fin n → ZMod q) (hh : ¬InBox W h) :
    (pad P o v W q z t).eval x h = 0 := by
  simp only [Table.eval,pad,unwrap_offset,offset_single, decide_eq_true_eq]
  exact ite_eq_right hh

variable [NeZero W]

lemma push_val (i : Fin n → ZMod W) (hW : W ≤ q) (j : Fin n) :
    (push q i j).val = (i j).val := ZMod.val_natCast_of_lt ((i j).val_lt.trans_le hW)

lemma offset_bound (i : Fin n → ZMod W) (ω : Vertex n) :
    offset (fun j => (i j).val) ω ≤ n*W := by
  have h : offset (fun j => (i j).val) ω ≤ ∑ _ : Fin n, W := by
    apply sum_le_sum
    intro j _
    split
    · exact (i j).val_lt.le
    · exact Nat.zero_le _
  simpa using h

lemma offset_cast (i : Fin n → ℕ) (ω : Vertex n) (r : ℕ) :
    offset (fun j => (i j : ZMod r)) ω = (↑(offset i ω) : ZMod r) := by
  simp [offset,Nat.cast_sum]

lemma offset_point (o : Fin n → F) (v : ℕ) (i : Fin n → ZMod W) (ω : Vertex n) :
    offset (point o v i) ω = offset o ω + (v:F)*↑(offset (fun j => (i j).val) ω) := by
  simp only [point,offset,Nat.cast_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

lemma pad_in (P : Table p (n+1) A) (o : Fin n → F) (v : ℕ) (z t : F)
    (i : Fin n → ZMod W) (j : Fin W) (hq : (n+1)*W ≤ q) :
    (pad P o v W q z t).eval (j.val:ZMod q) (push q i) =
    P.frozen (point o v i) (z+(v:F)*(j.val:F)) z t := by
  let a : Fin n → ℕ := fun j => (i j).val
  have hW : W ≤ q := by rw [Nat.add_mul,one_mul] at hq; omega
  have hb (ω : Vertex n) : j.val + offset a ω < q := by
    have hu : offset a ω ≤ n*W := offset_bound i ω
    rw [Nat.add_mul,one_mul] at hq
    omega
  have h0 (ω : Vertex n) : (offset (push q i) ω).val = offset a ω := by
    change (offset (fun k => (a k : ZMod q)) ω).val = _
    rw [offset_cast,ZMod.val_natCast_of_lt (by have := hb ω; omega)]
  have h1 (ω : Vertex n) : ((j.val:ZMod q) + offset (push q i) ω).val =
      j.val + offset a ω := by
    change ((j.val:ZMod q) + offset (fun k => (a k : ZMod q)) ω).val = _
    rw [offset_cast,← Nat.cast_add,ZMod.val_natCast_of_lt (hb ω)]
  have hh : ∀ k, (offset (push q i) (single k)).val < W := by
    intro k
    rw [offset_single,push_val i hW]
    exact (i k).val_lt
  simp only [Table.eval,pad,unwrap_offset,decide_eq_true_eq,ite_eq_left hh,Table.frozen]
  congr 1
  · funext ω
    rw [← Fin.cons_self_tail ω]
    cases e : ω 0 <;>
      simp [offset_cons,h0,h1,offset_point,a]
    congr 1
    ring
  · funext ω
    rw [← Fin.cons_self_tail ω]
    cases e : ω 0 <;> simp [offset_cons,h0,offset_point,a]


variable [NeZero q]

lemma box_sum (g : (Fin n → ZMod q) → ℝ) (hW : W ≤ q)
    (hg : ∀ h, ¬InBox W h → g h = 0) :
    ∑ h, g h = ∑ i : Fin n → ZMod W, g (push q i) := by
  rw [← sum_subset (filter_subset (InBox W) univ) (f:=g) (by
    intro h hh hnh
    exact hg h (fun e => hnh (mem_filter.mpr ⟨hh,e⟩)))]
  refine sum_bij' (fun h _ j => ((h j).val : ZMod W)) (fun i _ => push q i)
    (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
  · intro i _
    refine mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩
    rw [push_val i hW]
    exact (i j).val_lt
  · intro h hh
    funext j
    simp only [push,ZMod.val_natCast_of_lt ((mem_filter.mp hh).2 j),ZMod.natCast_zmod_val]
  · intro i _
    funext j
    simp [push_val i hW]
  · intro h hh
    congr 1
    funext j
    simp only [push,ZMod.val_natCast_of_lt ((mem_filter.mp hh).2 j),ZMod.natCast_zmod_val]

omit [NeZero W] in
lemma root_sum (g : ZMod q → ℝ) (hW : W ≤ q)
    (hg : ∀ h, ¬h.val < W → g h = 0) :
    ∑ h, g h = ∑ j : Fin W, g (j.val:ZMod q) := by
  rw [← sum_subset (filter_subset (fun h : ZMod q => h.val < W) univ) (f:=g) (by
    intro h hh hnh
    exact hg h (fun e => hnh (mem_filter.mpr ⟨hh,e⟩)))]
  refine sum_bij' (fun h hh => ⟨h.val,(mem_filter.mp hh).2⟩) (fun j _ => (j.val:ZMod q))
    (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _, (ZMod.val_natCast_of_lt (i.isLt.trans_le hW)).trans_lt i.isLt⟩
  · intro h _
    exact ZMod.natCast_zmod_val h
  · intro i _
    exact Fin.ext (ZMod.val_natCast_of_lt (i.isLt.trans_le hW))
  · intro h _
    exact (congrArg g (ZMod.natCast_zmod_val h)).symm

def subroot (w : F → ℝ) (z : F) (v W q : ℕ) (i : ZMod q) : ℝ :=
  if i.val < W then w (z + (v:F)*i.val) else 0

omit [NeZero W] [NeZero q] in
lemma subroot_unit {w : F → ℝ} (hw : ∀ x, |w x| ≤ 1) (z : F) (v W q : ℕ)
    (i : ZMod q) : |subroot w z v W q i| ≤ 1 := by
  unfold subroot
  split
  · exact hw _
  · norm_num

lemma pad_score [Fact p.Prime] (P : Table p (n+1) A) (w : F → ℝ)
    (o : Fin n → F) (v : ℕ) (z t : F) (hq : (n+1)*W ≤ q) :
    (pad P o v W q z t).score (subroot w z v W q) =
    ((W:ℝ)/q)^(n+1) * boxScore P w o v W z t := by
  let f (h : Fin n → ZMod q) (x : ZMod q) :=
    subroot w z v W q x * (pad P o v W q z t).eval x h
  have hW : W ≤ q := by rw [Nat.add_mul,one_mul] at hq; omega
  have sum : ∑ h, ∑ x, f h x =
      ∑ i : Fin n → ZMod W, ∑ j : Fin W, replaced P w v W (point o v i) z j t := by
    rw [box_sum _ hW (fun h hh => by simp [f,pad_out P o v z t _ h hh])]
    apply sum_congr rfl
    intro i _
    rw [root_sum _ hW (fun x hx => by simp [f,subroot,hx])]
    apply sum_congr rfl
    intro j _
    simp only [f,subroot, ZMod.val_natCast_of_lt (j.isLt.trans_le hW),ite_eq_left j.isLt,
      pad_in P o v z t i j hq, replaced]
  have hq0 : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hw0 : (W:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  change (𝔼 h, 𝔼 x, f h x) = _
  simp only [boxScore,Fintype.expect_eq_sum_div_card, div_eq_mul_inv,← Finset.sum_mul, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, Nat.cast_pow, sum, mul_pow, inv_pow, pow_succ]
  field_simp

#print axioms pad_score

end Scales.Double.Order
