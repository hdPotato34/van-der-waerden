import DSchedule

/-! The adaptive spectral estimate for table descent.
The characteristic is arbitrary prime and the alphabet may depend on p. -/
noncomputable section
namespace Scales.Double
open Schedule.Parameters Real
open scoped Classical

theorem spectral : Order.Spectral 66 := by
  intro p n ip A iA P M α hM hα hα' hαM hc hp
  by_cases hn : n = 0
  · subst n
    exact Initial.spectral_zero_cost P (by decide) hM hα hαM hc hp
  have hn' : 1 ≤ n := by omega
  let a := scale 25 n M
  have ha : Base n a := base n hM
  have hab : a ≤ Order.cost 66 n M :=
    pow_le_pow_right₀ (by linarith : 1 ≤ M)
      (Nat.pow_le_pow_right (Nat.succ_pos (n+1)) (by decide : 25 ≤ (66:ℕ)))
  obtain ⟨r,k,hr,h1,hra,hka,hdel⟩ := Initial.small_sizes hn' hM hα hαM
  obtain ⟨hb,hba⟩ := Initial.record_size hn' hM hα hα' hαM
  let u := make hn' ha
  have hS : a ≤ u.S := below 6 n ha.one
  have ht := packet hn' ha hra hka
  have hη : u.η ≤ 1 := (small_eta ha).trans (one_div_le_one_div_of_le
    (by norm_num) ha.one |>.trans (by norm_num))
  have hη₀ : 0 < u.η := exp_pos _
  have hsc := Initial.initial_loss hn' hM hα hαM
  have hsize : u.D^(n+4) ≤ Order.cost 66 n M := size hM hn'
  have hbounds := ht.bounds h1 hb (hba.trans hS) hη₀ hη hdel hsc hsize hp
  exact Initial.spectral P hn' hM hα hα' hc hr hbounds (ht.stages hn' h1)
    (hba.trans (hab.trans hp))

#print axioms spectral
end Scales.Double
