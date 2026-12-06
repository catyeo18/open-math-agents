import OMAReductions.R_LegendreConjecture_legendre_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1.H1 := by
  unfold OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1.H1
  intro h n hn
  obtain ⟨d, hd1, hd2, -, hp⟩ := h n hn
  have h2 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  refine ⟨n ^ 2 + d, Set.mem_Ioo.mpr ⟨?_, ?_⟩, hp⟩
  · first
    | omega
    | nlinarith
  · rw [h2]
    first
    | omega
    | nlinarith
