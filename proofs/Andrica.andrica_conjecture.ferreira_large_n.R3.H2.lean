import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R3

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R3.H2 := by
  intro m p q hm hlo hhi hgap hno
  have hm2 : m ≤ m ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left m hm
  have hsub : Finset.Ico p (p + m) ⊆ (Finset.Icc (m ^ 2) (4 * m ^ 2)).filter
      (fun x => (Finset.Ioc x (x + m)).filter Nat.Prime = ∅) := by
    intro x hx
    obtain ⟨hxlo, hxhi⟩ := Finset.mem_Ico.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans hlo hxlo, ?_⟩, ?_⟩
    · nlinarith
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hin, hprime⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ioc.mp hin
      exact hno a (by omega) (by omega) hprime
  simpa using Finset.card_le_card hsub
