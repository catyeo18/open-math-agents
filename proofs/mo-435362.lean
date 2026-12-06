import OMAStatements.S_mo_435362
import Mathlib

/-!
At θ = π/2 the printed profile equals 2 + 2/π - π while the unconstrained one is 2/π, and π ≠ 2.
For the corrected profile, the half-angle formulas give, for 0 < θ < π,
arctan (sin θ / (1 + cos θ)) = θ/2 and arctan (sin θ / (1 - cos θ)) = π/2 - θ/2, after which the
identity is algebraic; the endpoints θ = 0 and θ = π are checked directly.
-/

theorem OMA.solution : type_of% @OMA.S_mo_435362.main := by
  have hpi := Real.pi_pos
  have hk : Real.pi * Real.pi⁻¹ = 1 := mul_inv_cancel₀ hpi.ne'
  refine ⟨?_, ?_⟩
  · unfold OMA.S_mo_435362.printedProfile OMA.S_mo_435362.unconstrainedProfile
    rw [Real.sin_pi_div_two, Real.cos_pi_div_two,
      show (1 : ℝ) / (1 - 0) = 1 by norm_num, show (1 : ℝ) / (1 + 0) = 1 by norm_num,
      Real.arctan_one]
    intro h
    linarith [Real.pi_gt_three]
  · intro θ hθ
    unfold OMA.S_mo_435362.correctedProfile OMA.S_mo_435362.unconstrainedProfile
    rcases eq_or_lt_of_le hθ.1 with h0 | h0
    · subst h0
      rw [Real.sin_zero, Real.cos_zero]
      simp only [zero_div, Real.arctan_zero]
      ring
    rcases eq_or_lt_of_le hθ.2 with h1 | h1
    · subst h1
      rw [Real.sin_pi, Real.cos_pi]
      simp only [zero_div, Real.arctan_zero]
      linear_combination (-4) * hk
    have hc : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsq : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have := Real.sin_two_mul (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at this
    have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at this
    have hp : 0 < 1 + Real.cos θ := by rw [hcos]; nlinarith [mul_pos hc hc]
    have hm : 0 < 1 - Real.cos θ := by rw [hcos]; nlinarith [mul_pos hs hs]
    have eA : Real.sin θ / (1 + Real.cos θ) = Real.tan (θ / 2) := by
      rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hp.ne' hc.ne', hsin, hcos]
      ring
    have eB : Real.sin θ / (1 - Real.cos θ) = Real.tan (Real.pi / 2 - θ / 2) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
        div_eq_div_iff hm.ne' hs.ne', hsin, hcos]
      linear_combination (2 * Real.cos (θ / 2)) * hsq
    have hA : Real.arctan (Real.sin θ / (1 + Real.cos θ)) = θ / 2 := by
      rw [eA]
      exact Real.arctan_tan (by linarith) (by linarith)
    have hB : Real.arctan (Real.sin θ / (1 - Real.cos θ)) = Real.pi / 2 - θ / 2 := by
      rw [eB]
      exact Real.arctan_tan (by linarith) (by linarith)
    rw [hA, hB]
    linear_combination (2 * Real.cos θ - 2) * hk
