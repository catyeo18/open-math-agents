import OMAReductions.R_Erdos390_erdos_390_R1_H2_R1

open Filter Asymptotics Topology

theorem OMA.solution :
    OMA.R_Erdos390_erdos_390_R1_H2_R1.H1 := by
  intro hcore
  let u : ℕ → ℝ := fun n => ((Erdos390.f n : ℝ) - 2 * n) / ((n : ℝ) / Real.log n)
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / ε)
    set m : ℕ := max m0 1
    have hm1 : 1 ≤ m := le_max_right _ _
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    obtain ⟨N, hN2, hN⟩ := hcore m hm1
    have hstep : ∀ j k : ℕ, N ≤ j → j ≤ k → dist (u j) (u k) ≤ 1 / (m : ℝ) := by
      intro j k hj hjk
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlogj : Real.log (j : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < j))).ne'
      have hlogk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
      have hjk_pos : (0 : ℝ) < (j : ℝ) * (k : ℝ) := mul_pos hj_pos hk_pos
      have hbound := hN j k hj hjk
      rw [Real.dist_eq]
      have heq : u j - u k =
          ((((Erdos390.f j : ℝ) - 2 * (j : ℝ)) * Real.log (j : ℝ)) * (k : ℝ) -
            (((Erdos390.f k : ℝ) - 2 * (k : ℝ)) * Real.log (k : ℝ)) * (j : ℝ)) /
          ((j : ℝ) * (k : ℝ)) := by
        dsimp only [u]
        field_simp [hj_pos.ne', hk_pos.ne', hlogj, hlogk]
      rw [heq, abs_div, abs_of_pos hjk_pos, div_le_div_iff₀ hjk_pos hm_pos]
      linarith
    refine ⟨N, fun j hj k hk => ?_⟩
    have hlt : 1 / (m : ℝ) < ε := by
      rw [div_lt_iff₀ hm_pos]
      have hm0' : 1 / ε < (m : ℝ) := lt_of_lt_of_le hm0 (by exact_mod_cast le_max_left m0 1)
      have := (div_lt_iff₀ hε).mp hm0'
      linarith
    rcases le_total j k with hjk | hkj
    · exact lt_of_le_of_lt (hstep j k hj hjk) hlt
    · rw [dist_comm]
      exact lt_of_le_of_lt (hstep k j hk hkj) hlt
  exact cauchySeq_tendsto_of_complete hcauchy
