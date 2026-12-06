import OMAReductions.R_Erdos367_erdos_367_parts_i_R1_H2_R1

open Asymptotics Filter Erdos367

theorem OMA.solution :
    OMA.R_Erdos367_erdos_367_parts_i_R1_H2_R1.H1 := by
  intro hcore k hk
  let P : ℕ → ℕ := fun n => ∏ m ∈ Finset.Ico n (n + k), B 2 m
  let e : ℕ → ℝ := fun n => max 0 (Real.log (P n : ℝ) / Real.log (n : ℝ) - 2)
  refine ⟨e, ?_, ?_⟩
  · rw [isLittleO_iff]
    intro c hc
    set r : ℕ := ⌈1 / c⌉₊ + 1
    have hr1 : 1 ≤ r := by omega
    obtain ⟨N, hN⟩ := hcore k hk r hr1
    refine eventually_atTop.mpr ⟨max N 2, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hbound : P n ^ r ≤ n ^ (2 * r + 1) := hN n hnN
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have he_nn : 0 ≤ e n := le_max_left _ _
    have he_le : e n ≤ 1 / (r : ℝ) := by
      apply max_le (by positivity)
      by_cases hP0 : P n = 0
      · rw [hP0, Nat.cast_zero, Real.log_zero, zero_div, zero_sub]
        have : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
        linarith
      · have hPpos : (0 : ℝ) < (P n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hP0
        have hR : (P n : ℝ) ^ r ≤ (n : ℝ) ^ (2 * r + 1) := by exact_mod_cast hbound
        have hlog := Real.log_le_log (by positivity) hR
        rw [Real.log_pow, Real.log_pow] at hlog
        have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
        have hdiv : Real.log (P n : ℝ) / Real.log (n : ℝ) ≤ 2 + 1 / (r : ℝ) := by
          rw [div_le_iff₀ hlogn_pos]
          have h1 : (r : ℝ) * Real.log (P n : ℝ) ≤ (2 * (r : ℝ) + 1) * Real.log (n : ℝ) := by
            push_cast at hlog; linarith
          have h2 : Real.log (P n : ℝ) ≤ (2 * (r : ℝ) + 1) / (r : ℝ) * Real.log (n : ℝ) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hrpos]; linarith
          have h3 : (2 * (r : ℝ) + 1) / (r : ℝ) = 2 + 1 / (r : ℝ) := by field_simp [hrpos.ne']
          rw [h3] at h2
          linarith
        linarith
    have hrgt : 1 / c < (r : ℝ) := by push_cast [r]; linarith [Nat.le_ceil (1 / c)]
    have hinv : 1 / (r : ℝ) ≤ c := by
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      rw [div_le_iff₀ hrpos]
      have := (div_lt_iff₀ hc).mp hrgt
      linarith
    rw [Real.norm_of_nonneg he_nn, Pi.one_apply, norm_one, mul_one]
    exact le_trans he_le hinv
  · refine eventually_atTop.mpr ⟨2, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    by_cases hP0 : P n = 0
    · change (P n : ℝ) ≤ _
      rw [hP0, Nat.cast_zero]
      exact Real.rpow_nonneg hn_pos.le _
    · change (P n : ℝ) ≤ (n : ℝ) ^ (2 + e n)
      have hPpos : (0 : ℝ) < (P n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hP0
      have hge : Real.log (P n : ℝ) / Real.log (n : ℝ) ≤ 2 + e n := by
        have := le_max_right (0 : ℝ) (Real.log (P n : ℝ) / Real.log (n : ℝ) - 2)
        dsimp only [e]
        linarith
      have hmul : Real.log (P n : ℝ) ≤ (2 + e n) * Real.log (n : ℝ) :=
        (div_le_iff₀ hlogn_pos).mp hge
      calc (P n : ℝ) = Real.exp (Real.log (P n : ℝ)) := (Real.exp_log hPpos).symm
        _ ≤ Real.exp ((2 + e n) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hmul
        _ = (n : ℝ) ^ (2 + e n) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
