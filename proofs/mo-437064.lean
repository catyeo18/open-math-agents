import OMAStatements.S_mo_437064
import Mathlib

/-!
Completing the square: the product of the two Gaussian densities equals
`gaussianPDF 0 (2v) d * gaussianPDF (-d/2) (v/2) x`. Since the Gaussian measure with
nonzero variance is Lebesgue measure with that density, the convolution equals
`C * ∫ f dν`. The bounds follow from splitting the integral over `S` and `Sᶜ`, using `f ≤ 1`.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_437064.main := by
  intro v hv r d
  dsimp only
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hv2 : v / 2 ≠ 0 := div_ne_zero hv two_ne_zero
  have hreal : ∀ x : ℝ, gaussianPDFReal 0 v x * gaussianPDFReal 0 v (x + d) =
      gaussianPDFReal 0 (2 * v) d * gaussianPDFReal (-d / 2) (v / 2) x := by
    intro x
    simp only [gaussianPDFReal]
    push_cast
    have hs1 : √(2 * Real.pi * v) * √(2 * Real.pi * v) = 2 * Real.pi * v :=
      Real.mul_self_sqrt (by positivity)
    have hs2 : √(2 * Real.pi * (2 * v)) * √(2 * Real.pi * (v / 2)) = 2 * Real.pi * v := by
      rw [← Real.sqrt_mul (by positivity),
        show 2 * Real.pi * (2 * (v : ℝ)) * (2 * Real.pi * (v / 2)) = (2 * Real.pi * v) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    rw [mul_mul_mul_comm, mul_mul_mul_comm _ (Real.exp _), ← Real.exp_add, ← Real.exp_add,
      ← mul_inv, ← mul_inv, hs1, hs2]
    have hv0 : (v : ℝ) ≠ 0 := hvpos.ne'
    refine congrArg (fun t => (2 * Real.pi * v)⁻¹ * Real.exp t) ?_
    rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have key : ∀ x : ℝ, gaussianPDF 0 v x * gaussianPDF 0 v (x + d) =
      gaussianPDF 0 (2 * v) d * gaussianPDF (-d / 2) (v / 2) x := by
    intro x
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), hreal x]
  have hmono : Monotone (fun x : ℝ => OMA.S_mo_437064.cdf v (x + d)) := by
    intro a b hab
    exact measure_mono (Set.Iic_subset_Iic.2 (by linarith))
  have hfm : Measurable (fun x : ℝ => OMA.S_mo_437064.cdf v (x + d) ^ r) :=
    hmono.measurable.pow_const r
  have hf1 : ∀ x : ℝ, OMA.S_mo_437064.cdf v (x + d) ^ r ≤ 1 := by
    intro x
    exact pow_le_one₀ (by positivity) prob_le_one
  have hint : ∀ x : ℝ, gaussianPDF 0 v x *
      (((r + 1 : ℕ) : ENNReal) * gaussianPDF 0 v (x + d) * OMA.S_mo_437064.cdf v (x + d) ^ r) =
      (((r + 1 : ℕ) : ENNReal) * gaussianPDF 0 (2 * v) d) *
        (gaussianPDF (-d / 2) (v / 2) x * OMA.S_mo_437064.cdf v (x + d) ^ r) := by
    intro x
    calc _ = ((r + 1 : ℕ) : ENNReal) * (gaussianPDF 0 v x * gaussianPDF 0 v (x + d)) *
          OMA.S_mo_437064.cdf v (x + d) ^ r := by ring
      _ = _ := by rw [key x]; ring
  have heq : OMA.S_mo_437064.convolution v r d =
      (((r + 1 : ℕ) : ENNReal) * gaussianPDF 0 (2 * v) d) *
        ∫⁻ x, OMA.S_mo_437064.cdf v (x + d) ^ r ∂(gaussianReal (-d / 2) (v / 2)) := by
    calc OMA.S_mo_437064.convolution v r d
        = ∫⁻ x, (((r + 1 : ℕ) : ENNReal) * gaussianPDF 0 (2 * v) d) *
          (gaussianPDF (-d / 2) (v / 2) x * OMA.S_mo_437064.cdf v (x + d) ^ r) :=
          lintegral_congr (fun x => hint x)
      _ = (((r + 1 : ℕ) : ENNReal) * gaussianPDF 0 (2 * v) d) *
          ∫⁻ x, gaussianPDF (-d / 2) (v / 2) x * OMA.S_mo_437064.cdf v (x + d) ^ r :=
          lintegral_const_mul _ ((measurable_gaussianPDF _ _).mul hfm)
      _ = _ := by
          rw [gaussianReal_of_var_ne_zero _ hv2,
            lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hfm]
          rfl
  refine ⟨heq, fun S hS => ⟨?_, ?_⟩⟩
  · rw [heq]
    exact mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral S _) (by positivity)
  · rw [heq, ← lintegral_add_compl _ hS, mul_add]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∫⁻ x in Sᶜ, OMA.S_mo_437064.cdf v (x + d) ^ r ∂(gaussianReal (-d / 2) (v / 2))
        ≤ ∫⁻ _ in Sᶜ, 1 ∂(gaussianReal (-d / 2) (v / 2)) := lintegral_mono (fun x => hf1 x)
      _ = _ := setLIntegral_one _
