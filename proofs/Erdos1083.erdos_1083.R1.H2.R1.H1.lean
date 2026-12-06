import OMAReductions.R_Erdos1083_erdos_1083_R1_H2_R1

open Filter Asymptotics
open scoped EuclideanGeometry

theorem OMA.solution :
    OMA.R_Erdos1083_erdos_1083_R1_H2_R1.H1 := by
  intro hcore d hd ε hε
  set m : ℕ := max d ⌈1 / ε⌉₊
  have hdm : d ≤ m := le_max_left _ _
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h1m_le : (1 : ℝ) / (m : ℝ) ≤ ε := by
    have hceil : 1 / ε ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right d ⌈1 / ε⌉₊)
    rw [div_le_iff₀ hm_posR]
    have h1 := (div_le_iff₀ hε).mp hceil
    linarith
  obtain ⟨N, hN⟩ := hcore d hd m hdm
  rw [eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hbound : (n : ℝ) ^ ((2 * m - d : ℕ) : ℝ) ≤
      (minimalDistinctDistances (ℝ^d) n : ℝ) ^ ((m * d : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hN n hnN
  have hmd_posR : (0 : ℝ) < ((m * d : ℕ) : ℝ) := by positivity
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) hbound
    (by positivity : (0 : ℝ) ≤ 1 / ((m * d : ℕ) : ℝ))
  rw [← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_mul (Nat.cast_nonneg _),
    mul_one_div_cancel hmd_posR.ne', Real.rpow_one] at hpow
  have hexp : (2 : ℝ) / (d : ℝ) - ε ≤ ((2 * m - d : ℕ) : ℝ) * (1 / ((m * d : ℕ) : ℝ)) := by
    have hsub : ((2 * m - d : ℕ) : ℝ) = 2 * (m : ℝ) - (d : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    rw [hsub]
    push_cast
    have hsimp : (2 * (m : ℝ) - (d : ℝ)) * (1 / ((m : ℝ) * (d : ℝ))) =
        2 / (d : ℝ) - 1 / (m : ℝ) := by
      field_simp [hm_posR.ne', hd_posR.ne']
    linarith
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1R hexp) hpow
