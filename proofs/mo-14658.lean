import OMAStatements.S_mo_14658
import Mathlib

/-!
# Proof for mo-14658: Uniqueness of bivariate Gaussian law from marginals and linear spread

We prove uniqueness of a bivariate Gaussian measure `μ` on `ℝ × ℝ` given its two marginals
and the law of `a * p.1 + b * p.2` (`a ≠ 0`, `b ≠ 0`):
1. Every continuous linear functional on `ℝ × ℝ` lies in `L²(μ)` (and hence `L¹(μ)`), and
   products of coordinate projections are `μ`-integrable by `MemLp.integrable_mul`.
2. Equality of the pushforwards along `Prod.fst`, `Prod.snd`, and `fun p => a * p.1 + b * p.2`
   equates first and second moments of `p.1`, `p.2`, and `(a * p.1 + b * p.2)^2`; expanding
   the square and cancelling `2 * a * b ≠ 0` equates `∫ p, p.1 * p.2 ∂μ` and `∫ p, p.1 * p.2 ∂ν`.
3. Every `L : StrongDual ℝ (ℝ × ℝ)` splits as `u * p.1 + v * p.2`, so `μ` and `ν` share the
   same mean and variance for `L`, hence the same `charFunDual` by `IsGaussian.charFunDual_eq`,
   yielding `μ = ν` via `Measure.ext_of_charFunDual`.
-/

namespace OMA.P_mo_14658

open MeasureTheory ProbabilityTheory

private lemma memLp_clm {μ : Measure (ℝ × ℝ)} [IsGaussian μ]
    (L : (ℝ × ℝ) →L[ℝ] ℝ) : MemLp (⇑L) 2 μ := by
  refine ((IsGaussian.memLp_id μ 2 (by norm_num)).norm.const_mul ‖L‖).mono'
    L.continuous.aestronglyMeasurable (Filter.Eventually.of_forall (fun p => ?_))
  simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg L) (norm_nonneg p))] using
    L.le_opNorm p

private lemma integrable_fst {μ : Measure (ℝ × ℝ)} [IsGaussian μ] :
    Integrable Prod.fst μ :=
  ContinuousLinearMap.integrable_comp (ContinuousLinearMap.fst ℝ ℝ ℝ) IsGaussian.integrable_id

private lemma integrable_snd {μ : Measure (ℝ × ℝ)} [IsGaussian μ] :
    Integrable Prod.snd μ :=
  ContinuousLinearMap.integrable_comp (ContinuousLinearMap.snd ℝ ℝ ℝ) IsGaussian.integrable_id

private lemma integrable_fst_sq {μ : Measure (ℝ × ℝ)} [IsGaussian μ] :
    Integrable (fun p : ℝ × ℝ => p.1 ^ 2) μ := by
  have h := memLp_clm (μ := μ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
  simpa [Pi.mul_def, sq] using h.integrable_mul h

private lemma integrable_snd_sq {μ : Measure (ℝ × ℝ)} [IsGaussian μ] :
    Integrable (fun p : ℝ × ℝ => p.2 ^ 2) μ := by
  have h := memLp_clm (μ := μ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
  simpa [Pi.mul_def, sq] using h.integrable_mul h

private lemma integrable_fst_mul_snd {μ : Measure (ℝ × ℝ)} [IsGaussian μ] :
    Integrable (fun p : ℝ × ℝ => p.1 * p.2) μ :=
  (memLp_clm (μ := μ) (ContinuousLinearMap.fst ℝ ℝ ℝ)).integrable_mul
    (memLp_clm (μ := μ) (ContinuousLinearMap.snd ℝ ℝ ℝ))

private lemma integral_lin_sq (μ : Measure (ℝ × ℝ)) [IsGaussian μ] (u v : ℝ) :
    ∫ p : ℝ × ℝ, (u * p.1 + v * p.2) ^ 2 ∂μ =
      u ^ 2 * ∫ p : ℝ × ℝ, p.1 ^ 2 ∂μ +
        (2 * u * v) * ∫ p : ℝ × ℝ, p.1 * p.2 ∂μ +
        v ^ 2 * ∫ p : ℝ × ℝ, p.2 ^ 2 ∂μ := by
  have h1 : Integrable (fun p : ℝ × ℝ => u ^ 2 * p.1 ^ 2) μ :=
    integrable_fst_sq.const_mul _
  have h12 : Integrable (fun p : ℝ × ℝ => (2 * u * v) * (p.1 * p.2)) μ :=
    integrable_fst_mul_snd.const_mul _
  have h2 : Integrable (fun p : ℝ × ℝ => v ^ 2 * p.2 ^ 2) μ :=
    integrable_snd_sq.const_mul _
  have h112 : Integrable (fun p : ℝ × ℝ => u ^ 2 * p.1 ^ 2 + (2 * u * v) * (p.1 * p.2)) μ :=
    h1.add h12
  have heq : (fun p : ℝ × ℝ => (u * p.1 + v * p.2) ^ 2) =
      fun p : ℝ × ℝ => (u ^ 2 * p.1 ^ 2 + (2 * u * v) * (p.1 * p.2)) + v ^ 2 * p.2 ^ 2 := by
    funext p
    ring
  rw [heq, integral_add h112 h2, integral_add h1 h12,
    integral_const_mul, integral_const_mul, integral_const_mul]

private lemma integral_lin (μ : Measure (ℝ × ℝ)) [IsGaussian μ] (u v : ℝ) :
    ∫ p : ℝ × ℝ, u * p.1 + v * p.2 ∂μ =
      u * ∫ p : ℝ × ℝ, p.1 ∂μ + v * ∫ p : ℝ × ℝ, p.2 ∂μ := by
  have hu : Integrable (fun p : ℝ × ℝ => u * p.1) μ := integrable_fst.const_mul _
  have hv : Integrable (fun p : ℝ × ℝ => v * p.2) μ := integrable_snd.const_mul _
  rw [integral_add hu hv, integral_const_mul, integral_const_mul]

end OMA.P_mo_14658

theorem OMA.solution : type_of% @OMA.S_mo_14658.main := by
  intro μ ν _ _ a b ha hb hfst hsnd hlin
  have h1 : ∫ p : ℝ × ℝ, p.1 ∂μ = ∫ p : ℝ × ℝ, p.1 ∂ν := by
    calc
      ∫ p : ℝ × ℝ, p.1 ∂μ
          = ∫ y : ℝ, id y ∂(μ.map Prod.fst) :=
            (MeasureTheory.integral_map continuous_fst.aemeasurable
              continuous_id.aestronglyMeasurable).symm
      _ = ∫ y : ℝ, id y ∂(ν.map Prod.fst) := by rw [hfst]
      _ = ∫ p : ℝ × ℝ, p.1 ∂ν :=
            MeasureTheory.integral_map continuous_fst.aemeasurable
              continuous_id.aestronglyMeasurable
  have h2 : ∫ p : ℝ × ℝ, p.2 ∂μ = ∫ p : ℝ × ℝ, p.2 ∂ν := by
    calc
      ∫ p : ℝ × ℝ, p.2 ∂μ
          = ∫ y : ℝ, id y ∂(μ.map Prod.snd) :=
            (MeasureTheory.integral_map continuous_snd.aemeasurable
              continuous_id.aestronglyMeasurable).symm
      _ = ∫ y : ℝ, id y ∂(ν.map Prod.snd) := by rw [hsnd]
      _ = ∫ p : ℝ × ℝ, p.2 ∂ν :=
            MeasureTheory.integral_map continuous_snd.aemeasurable
              continuous_id.aestronglyMeasurable
  have h11 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂μ = ∫ p : ℝ × ℝ, p.1 ^ 2 ∂ν := by
    calc
      ∫ p : ℝ × ℝ, p.1 ^ 2 ∂μ
          = ∫ y : ℝ, y ^ 2 ∂(μ.map Prod.fst) :=
            (MeasureTheory.integral_map continuous_fst.aemeasurable
              (continuous_pow 2).aestronglyMeasurable).symm
      _ = ∫ y : ℝ, y ^ 2 ∂(ν.map Prod.fst) := by rw [hfst]
      _ = ∫ p : ℝ × ℝ, p.1 ^ 2 ∂ν :=
            MeasureTheory.integral_map continuous_fst.aemeasurable
              (continuous_pow 2).aestronglyMeasurable
  have h22 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂μ = ∫ p : ℝ × ℝ, p.2 ^ 2 ∂ν := by
    calc
      ∫ p : ℝ × ℝ, p.2 ^ 2 ∂μ
          = ∫ y : ℝ, y ^ 2 ∂(μ.map Prod.snd) :=
            (MeasureTheory.integral_map continuous_snd.aemeasurable
              (continuous_pow 2).aestronglyMeasurable).symm
      _ = ∫ y : ℝ, y ^ 2 ∂(ν.map Prod.snd) := by rw [hsnd]
      _ = ∫ p : ℝ × ℝ, p.2 ^ 2 ∂ν :=
            MeasureTheory.integral_map continuous_snd.aemeasurable
              (continuous_pow 2).aestronglyMeasurable
  have h_ab_sq :
      ∫ p : ℝ × ℝ, (a * p.1 + b * p.2) ^ 2 ∂μ =
        ∫ p : ℝ × ℝ, (a * p.1 + b * p.2) ^ 2 ∂ν := by
    have hcont : Continuous (fun p : ℝ × ℝ => a * p.1 + b * p.2) :=
      (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)
    calc
      ∫ p : ℝ × ℝ, (a * p.1 + b * p.2) ^ 2 ∂μ
          = ∫ y : ℝ, y ^ 2 ∂(μ.map (fun p : ℝ × ℝ => a * p.1 + b * p.2)) :=
            (MeasureTheory.integral_map hcont.aemeasurable
              (continuous_pow 2).aestronglyMeasurable).symm
      _ = ∫ y : ℝ, y ^ 2 ∂(ν.map (fun p : ℝ × ℝ => a * p.1 + b * p.2)) := by rw [hlin]
      _ = ∫ p : ℝ × ℝ, (a * p.1 + b * p.2) ^ 2 ∂ν :=
            MeasureTheory.integral_map hcont.aemeasurable
              (continuous_pow 2).aestronglyMeasurable
  have h12 : ∫ p : ℝ × ℝ, p.1 * p.2 ∂μ = ∫ p : ℝ × ℝ, p.1 * p.2 ∂ν := by
    have hμ := OMA.P_mo_14658.integral_lin_sq μ a b
    have hν := OMA.P_mo_14658.integral_lin_sq ν a b
    rw [h11, h22] at hμ
    rw [h_ab_sq, hν] at hμ
    have hscaled :
        (2 * a * b) * ∫ p : ℝ × ℝ, p.1 * p.2 ∂μ =
          (2 * a * b) * ∫ p : ℝ × ℝ, p.1 * p.2 ∂ν := by
      linarith
    have hne : 2 * a * b ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha) hb
    exact mul_left_cancel₀ hne hscaled
  apply MeasureTheory.Measure.ext_of_charFunDual
  ext L
  rw [ProbabilityTheory.IsGaussian.charFunDual_eq,
    ProbabilityTheory.IsGaussian.charFunDual_eq]
  let u : ℝ := L (1, 0)
  let v : ℝ := L (0, 1)
  have hL_eq : (⇑L : ℝ × ℝ → ℝ) = fun p => u * p.1 + v * p.2 := by
    funext p
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp [u, v]
    ring
  have hmean : ∫ x : ℝ × ℝ, L x ∂μ = ∫ x : ℝ × ℝ, L x ∂ν := by
    have hLμ : ∫ x : ℝ × ℝ, L x ∂μ = ∫ p : ℝ × ℝ, u * p.1 + v * p.2 ∂μ := by
      simp [hL_eq]
    have hLν : ∫ x : ℝ × ℝ, L x ∂ν = ∫ p : ℝ × ℝ, u * p.1 + v * p.2 ∂ν := by
      simp [hL_eq]
    rw [hLμ, hLν, OMA.P_mo_14658.integral_lin μ u v,
      OMA.P_mo_14658.integral_lin ν u v, h1, h2]
  have hsq : ∫ x : ℝ × ℝ, (L x) ^ 2 ∂μ = ∫ x : ℝ × ℝ, (L x) ^ 2 ∂ν := by
    have hLμ : ∫ x : ℝ × ℝ, (L x) ^ 2 ∂μ = ∫ p : ℝ × ℝ, (u * p.1 + v * p.2) ^ 2 ∂μ := by
      simp [hL_eq]
    have hLν : ∫ x : ℝ × ℝ, (L x) ^ 2 ∂ν = ∫ p : ℝ × ℝ, (u * p.1 + v * p.2) ^ 2 ∂ν := by
      simp [hL_eq]
    rw [hLμ, hLν, OMA.P_mo_14658.integral_lin_sq μ u v,
      OMA.P_mo_14658.integral_lin_sq ν u v, h11, h12, h22]
  have hvar :
      ProbabilityTheory.variance (⇑L) μ = ProbabilityTheory.variance (⇑L) ν := by
    rw [ProbabilityTheory.variance_eq_sub (OMA.P_mo_14658.memLp_clm L),
      ProbabilityTheory.variance_eq_sub (OMA.P_mo_14658.memLp_clm L)]
    change ∫ x : ℝ × ℝ, (L x) ^ 2 ∂μ - (∫ x : ℝ × ℝ, L x ∂μ) ^ 2 =
      ∫ x : ℝ × ℝ, (L x) ^ 2 ∂ν - (∫ x : ℝ × ℝ, L x ∂ν) ^ 2
    rw [hsq, hmean]
  have hL_int_μ : MeasureTheory.Integrable (⇑L) μ :=
    ContinuousLinearMap.integrable_comp L ProbabilityTheory.IsGaussian.integrable_id
  have hL_int_ν : MeasureTheory.Integrable (⇑L) ν :=
    ContinuousLinearMap.integrable_comp L ProbabilityTheory.IsGaussian.integrable_id
  change Complex.exp ((∫ x : ℝ × ℝ, Complex.ofRealCLM (L x) ∂μ) * Complex.I -
      ↑(ProbabilityTheory.variance (⇑L) μ) / 2) =
    Complex.exp ((∫ x : ℝ × ℝ, Complex.ofRealCLM (L x) ∂ν) * Complex.I -
      ↑(ProbabilityTheory.variance (⇑L) ν) / 2)
  rw [Complex.ofRealCLM.integral_comp_comm hL_int_μ,
    Complex.ofRealCLM.integral_comp_comm hL_int_ν, hmean, hvar]
