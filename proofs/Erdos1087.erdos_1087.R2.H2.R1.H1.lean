import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R1

open Filter Asymptotics Finset Erdos1087
open scoped EuclideanGeometry Classical

theorem OMA.solution :
    OMA.R_Erdos1087_erdos_1087_R2_H2_R1.H1 := by
  intro hcore ε hε
  obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / ε)
  set m : ℕ := max m0 1
  have hm1 : 1 ≤ m := le_max_right _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1m_le : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_pos]
    have hm0' : 1 / ε < (m : ℝ) := lt_of_lt_of_le hm0 (by exact_mod_cast le_max_left m0 1)
    have := (div_lt_iff₀ hε).mp hm0'
    linarith
  obtain ⟨C, hC1, hC⟩ := hcore m hm1
  refine ⟨(C : ℝ), by exact_mod_cast (by omega : 0 < C), fun P => ?_⟩
  by_cases hP3 : 3 ≤ P.card
  · have hnat := hC P hP3
    have hR : (((P.powersetCard 3).filter HasRepeatedDistance).card : ℝ) ^ m ≤
        (C : ℝ) * (P.card : ℝ) ^ (2 * m + 1) := by
      exact_mod_cast hnat
    have hP1 : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ P.card)
    have hC1R : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC1
    have hCm : (C : ℝ) ≤ (C : ℝ) ^ m := le_self_pow₀ hC1R (by omega)
    have hpow_le : (((P.powersetCard 3).filter HasRepeatedDistance).card : ℝ) ^ m ≤
        ((C : ℝ) * (P.card : ℝ) ^ (2 + ε)) ^ m := by
      rw [mul_pow, ← Real.rpow_natCast ((P.card : ℝ) ^ (2 + ε)) m,
        ← Real.rpow_mul (by positivity)]
      calc (((P.powersetCard 3).filter HasRepeatedDistance).card : ℝ) ^ m
          ≤ (C : ℝ) * (P.card : ℝ) ^ (2 * m + 1) := hR
        _ ≤ (C : ℝ) ^ m * (P.card : ℝ) ^ (2 * m + 1) :=
            mul_le_mul_of_nonneg_right hCm (by positivity)
        _ = (C : ℝ) ^ m * (P.card : ℝ) ^ ((2 * m + 1 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]
        _ ≤ (C : ℝ) ^ m * (P.card : ℝ) ^ ((2 + ε) * (m : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 ?_) (by positivity)
            push_cast
            have h1 : (1 : ℝ) ≤ ε * (m : ℝ) := (div_le_iff₀ hm_pos).mp h1m_le
            linarith
    exact le_of_pow_le_pow_left₀ (by omega : m ≠ 0) (by positivity) hpow_le
  · have hemp : P.powersetCard 3 = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
    simp [hemp]
    positivity
