import OMAStatements.S_mo_349424
import Mathlib

/-!
Take N = 2 and a = (1, -1). With L = 1/(2δ) > 1 the short sum is the indicator of [-L, 0] minus
the indicator of [1-L, 1], so shortMean = δ² (L + L - 2 (L - 1)) = 2 δ². The exponential sum is
1 - exp(2πiθ), of norm at most 2π|θ|, so arcMean ≤ (2π)² (2δ³/3). For δ = 1/(4(1 + Cπ²)) the
inequality shortMean ≤ C arcMean fails.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_349424.main := by
  rintro ⟨C, hC0, hC⟩
  obtain ⟨a, ha0, ha1⟩ : ∃ a : Fin 2 → ℂ, a 0 = 1 ∧ a 1 = -1 := ⟨![1, -1], rfl, rfl⟩
  have hshort : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → OMA.S_mo_349424.shortMean 2 a δ = 2 * δ ^ 2 := by
    intro δ hδ hδ2
    obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (2 * δ)⁻¹ := ⟨_, rfl⟩
    have hL : 1 < L := by
      rw [hLdef]
      exact (one_lt_inv₀ (by positivity)).2 (by linarith)
    unfold OMA.S_mo_349424.shortMean
    rw [← hLdef]
    have hpt : ∀ x : ℝ, ‖(δ : ℂ) * ∑ n : Fin 2,
        (if x ≤ (n.val : ℝ) ∧ (n.val : ℝ) ≤ x + L then a n else 0)‖ ^ 2 =
        δ ^ 2 * ((Set.Icc (-L) 0).indicator 1 x + (Set.Icc (1 - L) 1).indicator 1 x -
          2 * (Set.Icc (1 - L) 0).indicator 1 x) := by
      intro x
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
      by_cases h0 : x ≤ 0 ∧ 0 ≤ x + L <;> by_cases h1 : x ≤ 1 ∧ 1 ≤ x + L
      · rw [if_pos h0, if_pos h1, ha0, ha1,
          Set.indicator_of_mem (show x ∈ Set.Icc (-L) 0 from ⟨by linarith [h0.2], h0.1⟩),
          Set.indicator_of_mem (show x ∈ Set.Icc (1 - L) 1 from ⟨by linarith [h1.2], h1.1⟩),
          Set.indicator_of_mem (show x ∈ Set.Icc (1 - L) 0 from ⟨by linarith [h1.2], h0.1⟩)]
        norm_num
      · rw [if_pos h0, if_neg h1, ha0,
          Set.indicator_of_mem (show x ∈ Set.Icc (-L) 0 from ⟨by linarith [h0.2], h0.1⟩),
          Set.indicator_of_notMem (fun hm : x ∈ Set.Icc (1 - L) 1 =>
            h1 ⟨hm.2, by linarith [hm.1]⟩),
          Set.indicator_of_notMem (fun hm : x ∈ Set.Icc (1 - L) 0 =>
            h1 ⟨by linarith [hm.2], by linarith [hm.1]⟩)]
        norm_num
      · rw [if_neg h0, if_pos h1, ha1,
          Set.indicator_of_notMem (fun hm : x ∈ Set.Icc (-L) 0 =>
            h0 ⟨hm.2, by linarith [hm.1]⟩),
          Set.indicator_of_mem (show x ∈ Set.Icc (1 - L) 1 from ⟨by linarith [h1.2], h1.1⟩),
          Set.indicator_of_notMem (fun hm : x ∈ Set.Icc (1 - L) 0 =>
            h0 ⟨hm.2, by linarith [hm.1]⟩)]
        norm_num
      · rw [if_neg h0, if_neg h1,
          Set.indicator_of_notMem (fun hm : x ∈ Set.Icc (-L) 0 =>
            h0 ⟨hm.2, by linarith [hm.1]⟩),
          Set.indicator_of_notMem (fun hm : x ∈ Set.Icc (1 - L) 1 =>
            h1 ⟨hm.2, by linarith [hm.1]⟩),
          Set.indicator_of_notMem (fun hm : x ∈ Set.Icc (1 - L) 0 =>
            h0 ⟨hm.2, by linarith [hm.1]⟩)]
        norm_num
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
    have hi0 : Integrable ((Set.Icc (-L) 0).indicator (1 : ℝ → ℝ)) :=
      IntegrableOn.integrable_indicator
        (integrableOn_const (C := (1 : ℝ)) (s := Set.Icc (-L) 0) (μ := volume)
          measure_Icc_lt_top.ne) measurableSet_Icc
    have hi1 : Integrable ((Set.Icc (1 - L) 1).indicator (1 : ℝ → ℝ)) :=
      IntegrableOn.integrable_indicator
        (integrableOn_const (C := (1 : ℝ)) (s := Set.Icc (1 - L) 1) (μ := volume)
          measure_Icc_lt_top.ne) measurableSet_Icc
    have hi01 : Integrable ((Set.Icc (1 - L) 0).indicator (1 : ℝ → ℝ)) :=
      IntegrableOn.integrable_indicator
        (integrableOn_const (C := (1 : ℝ)) (s := Set.Icc (1 - L) 0) (μ := volume)
          measure_Icc_lt_top.ne) measurableSet_Icc
    have hsum : Integrable (fun x => (Set.Icc (-L) 0).indicator (1 : ℝ → ℝ) x +
        (Set.Icc (1 - L) 1).indicator (1 : ℝ → ℝ) x) := hi0.add hi1
    rw [integral_const_mul, integral_sub hsum (hi01.const_mul 2), integral_add hi0 hi1,
      integral_const_mul, integral_indicator_one measurableSet_Icc,
      integral_indicator_one measurableSet_Icc, integral_indicator_one measurableSet_Icc,
      Real.volume_real_Icc_of_le (show -L ≤ 0 by linarith),
      Real.volume_real_Icc_of_le (show 1 - L ≤ 1 by linarith),
      Real.volume_real_Icc_of_le (show 1 - L ≤ 0 by linarith)]
    ring
  have harc : ∀ δ : ℝ, 0 < δ →
      OMA.S_mo_349424.arcMean 2 a δ ≤ (2 * Real.pi) ^ 2 * (2 * δ ^ 3 / 3) := by
    intro δ hδ
    unfold OMA.S_mo_349424.arcMean
    have hpt : ∀ θ : ℝ, ‖∑ n : Fin 2, a n *
        Complex.exp (Complex.I * ↑(2 * Real.pi * (n.val : ℝ) * θ))‖ ^ 2 ≤
        (2 * Real.pi) ^ 2 * θ ^ 2 := by
      intro θ
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, ha0,
        ha1]
      rw [show 2 * Real.pi * 0 * θ = 0 by ring, show 2 * Real.pi * 1 * θ = 2 * Real.pi * θ by ring,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
        show (1 : ℂ) + -1 * Complex.exp (Complex.I * ↑(2 * Real.pi * θ)) =
          -(Complex.exp (Complex.I * ↑(2 * Real.pi * θ)) - 1) by ring, norm_neg]
      have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * θ)
      rw [Real.norm_eq_abs] at h1
      calc _ ≤ |2 * Real.pi * θ| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (2 * Real.pi) ^ 2 * θ ^ 2 := by rw [sq_abs]; ring
    have hcont : Continuous fun θ : ℝ => ‖∑ n : Fin 2, a n *
        Complex.exp (Complex.I * ↑(2 * Real.pi * (n.val : ℝ) * θ))‖ ^ 2 := by fun_prop
    have hcont2 : Continuous fun θ : ℝ => (2 * Real.pi) ^ 2 * θ ^ 2 := by fun_prop
    calc _ ≤ ∫ θ in -δ..δ, (2 * Real.pi) ^ 2 * θ ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
            (hcont2.intervalIntegrable _ _) (fun θ _ => hpt θ)
      _ = (2 * Real.pi) ^ 2 * (2 * δ ^ 3 / 3) := by
          rw [intervalIntegral.integral_const_mul, integral_pow]
          push_cast
          ring
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C * Real.pi ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg hC0 (sq_nonneg _)
  have hpos : 0 < 4 * (1 + K) := by linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / (4 * (1 + K)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact div_pos one_pos hpos
  have hδK : δ * (4 * (1 + K)) = 1 := by
    rw [hδdef, one_div, inv_mul_cancel₀ hpos.ne']
  have hKδ : 0 ≤ K * δ := mul_nonneg hK0 hδ.le
  have hδ2 : δ < 1 / 2 := by nlinarith
  have hKd : K * δ < 1 / 4 := by nlinarith
  have h := hC 2 a δ hδ
  rw [hshort δ hδ hδ2] at h
  have h2 := mul_le_mul_of_nonneg_left (harc δ hδ) hC0
  have hd2 : 0 < δ ^ 2 := pow_pos hδ 2
  have hfin : K * δ * δ ^ 2 < 1 / 4 * δ ^ 2 := mul_lt_mul_of_pos_right hKd hd2
  have heq : C * ((2 * Real.pi) ^ 2 * (2 * δ ^ 3 / 3)) = 8 / 3 * (K * δ * δ ^ 2) := by
    rw [hK]
    ring
  linarith
