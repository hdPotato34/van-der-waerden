import DTransferState
import DTransferCube

/-! A random cyclic origin preserves every ambient mean. The small set of
origins causing any wrap is charged only once, before selecting one box. -/

noncomputable section
namespace Scales.Double.Transfer
open Finset Real Transport Transport.Walk
open scoped Classical BigOperators

variable {p n N U e : ℕ} [NeZero N] [NeZero U]

def Plain (U e : ℕ) (l : Index N n) : Prop := ∀ i, (l i).val + e*U ≤ N

def embed (l : Index N n) (e : ℕ) (z : Index U n) : Index N n :=
  l + fun i => ((e*(z i).val:ℕ):ZMod N)

def origin (o : Fin n → ZMod p) (v : ℕ) (l : Index N n) : Fin n → ZMod p :=
  physical o v l

omit [NeZero N] in
theorem Plain.bound {l : Index N n} (hl : Plain U e l) (he : 1 ≤ e)
    (z : Index U n) (i : Fin n) : (l i).val + e*(z i).val < N :=
  lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) he) _) (hl i)

theorem Plain.coord {l : Index N n} (hl : Plain U e l) (he : 1 ≤ e)
    (z : Index U n) (i : Fin n) :
    (embed l e z i).val = (l i).val + e*(z i).val := by
  have hlt := hl.bound he z i
  have hc : (↑(e*(z i).val) : ZMod N).val = e*(z i).val :=
    ZMod.val_natCast_of_lt (by omega)
  change (l i + (↑(e*(z i).val) : ZMod N)).val = _
  rw [ZMod.val_add, hc, Nat.mod_eq_of_lt hlt]

theorem Plain.physical {l : Index N n} (hl : Plain U e l) (he : 1 ≤ e)
    (z : Index U n) (o : Fin n → ZMod p) (v : ℕ) :
    physical (origin o v l) (↑(v*e):ZMod p) z = physical o v (embed l e z) := by
  funext i
  simp only [origin,physical_coords,coords,hl.coord he,Nat.cast_add,Nat.cast_mul]
  ring

omit [NeZero U] in
theorem tail (ht : e*U ≤ N) :
    Delete.miss (Plain (n := n) (N := N) U e) ≤ n*(e:ℝ)*U/N := by
  have h1 : Delete.miss (fun a : ZMod N => a.val + e*U ≤ N) ≤ (e:ℝ)*U/N := by
    have hh (p : ZMod N → Prop) [DecidablePred p] : Delete.miss p =
        ((univ.filter fun a => ¬ p a).card:ℝ) / N := by
      rw [Delete.miss_card,ZMod.card]
      congr 3
      ext
      simp
    rw [hh, ← Nat.cast_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply le_trans (b := (Ico (N-e*U) N).card)
    · exact card_le_card_of_injOn ZMod.val (fun a ha => by
        have h := (mem_filter.mp ha).2
        have := a.val_lt
        exact mem_Ico.mpr ⟨by omega,by omega⟩)
        (fun _ _ _ _ he => ZMod.val_injective N he)
    · rw [Nat.card_Ico]
      omega
  have hm (i : Fin n) :
      Delete.miss (fun l : Index N n => (l i).val + e*U ≤ N) ≤ (e:ℝ)*U/N := by
    rw [Delete.miss_resample i]
    simpa only [Function.update_self,Fintype.expect_const] using h1
  exact (Delete.miss_all _ hm).trans_eq (by rw [Fintype.card_fin]; ring)

theorem embed_mean (e : ℕ) (g : Index N n → ℝ) :
    (𝔼 l, 𝔼 z : Index U n, g (embed l e z)) = 𝔼 x, g x := by
  rw [expect_comm]
  have he (z : Index U n) : (𝔼 l, g (embed l e z)) = 𝔼 x, g x := by
    exact Fintype.expect_equiv (Equiv.addRight (fun i => ((e*(z i).val:ℕ):ZMod N))) _ _
      (fun _ => rfl)
  simp only [he,Fintype.expect_const]

theorem choose_origin {γ a : ℝ} (he : e*U ≤ N) (ht : n*(e:ℝ)*U ≤ γ*N)
    (ha : 0 ≤ a) (g : Index N n → ℝ) (hlo : ∀ x, -a ≤ g x) (hhi : ∀ x, g x ≤ 1) :
    ∃ l, Plain U e l ∧ (𝔼 x, g x) ≤ (𝔼 z : Index U n, g (embed l e z)) + (1+a)*γ := by
  let avg := fun l => 𝔼 z : Index U n, g (embed l e z)
  let choose := fun l : Index N n => if Plain U e l then l else 0
  have hpl (l) : Plain U e (choose l) := by
    by_cases h : Plain U e l
    · simp [choose,h]
    · rw [show choose l = 0 by simp [choose,h]]
      intro i
      simpa using he
  have hstep (l) : avg l ≤ avg (choose l) + (1+a)*Delete.reject (Plain U e l) := by
    by_cases h : Plain U e l
    · simp [choose,Delete.reject,h]
    · have hu : avg l ≤ 1 := expect_le univ_nonempty fun _ _ => hhi _
      have hd : -a ≤ avg (choose l) := le_expect univ_nonempty fun _ _ => hlo _
      rw [Delete.reject,ite_eq_right h]
      linarith
  have hh := expect_le_expect (s := univ) fun l _ => hstep l
  rw [expect_add_distrib, ← mul_expect] at hh
  have hmiss : Delete.miss (Plain (n := n) (N := N) U e) ≤ γ :=
    (tail he).trans ((div_le_iff₀ (show (0:ℝ) < N by exact_mod_cast NeZero.pos N)).mpr ht)
  obtain ⟨t,_,hmax⟩ := exists_le_of_le_expect univ_nonempty
    (le_refl (𝔼 l, avg (choose l)))
  refine ⟨choose t,hpl t,?_⟩
  rw [← embed_mean (U := U) e]
  exact hh.trans (add_le_add hmax (mul_le_mul_of_nonneg_left hmiss (by positivity)))

#print axioms choose_origin
end Scales.Double.Transfer
