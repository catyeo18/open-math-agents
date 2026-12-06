import OMAReductions.R_Erdos1087_erdos_1087_R1_H2_R1

open Filter Asymptotics Erdos1087

theorem OMA.solution :
    OMA.R_Erdos1087_erdos_1087_R1_H2_R1.H1 := by
  intro hcore ε hε _
  set m : ℕ := max 3 ⌈1 / ε⌉₊
  have hm3 : 3 ≤ m := le_max_left _ _
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1m_le : (1 : ℝ) / (m : ℝ) ≤ ε := by
    have hceil : 1 / ε ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 3 ⌈1 / ε⌉₊)
    rw [div_le_iff₀ hm_posR]
    have h1 := (div_le_iff₀ hε).mp hceil
    linarith
  obtain ⟨C, N, _, hN⟩ := hcore m hm3
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ) ^ ((1 : ℝ) / (m : ℝ)), ?_⟩
  rw [eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hbound : ((f n : ℝ)) ^ (m : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ ((3 * m + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hN n hnN
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hbound
    (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hm_posR.ne', Real.rpow_one,
    Real.mul_rpow (Nat.cast_nonneg C) (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    ← Real.rpow_mul (Nat.cast_nonneg n)] at hpow
  have hexp : ((3 * m + 1 : ℕ) : ℝ) * (1 / (m : ℝ)) ≤ 3 + ε := by
    push_cast
    have hsimp : (3 * (m : ℝ) + 1) * (1 / (m : ℝ)) = 3 + 1 / (m : ℝ) := by
      field_simp [hm_posR.ne']
    linarith
  have hnpow : (n : ℝ) ^ (((3 * m + 1 : ℕ) : ℝ) * (1 / (m : ℝ))) ≤ (n : ℝ) ^ (3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1R hexp
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact le_trans hpow (mul_le_mul_of_nonneg_left hnpow (Real.rpow_nonneg (Nat.cast_nonneg C) _))
