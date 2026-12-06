import OMAStatements.S_mo_237367

/-!
# Exponential clock on the product space

Source: https://mathoverflow.net/questions/237367

We witness the required clock on `Ω × ℝ≥0` by the second coordinate projection `Prod.snd`.
With `clockMeasure := (expMeasure 1).map Real.toNNReal`, both factors in `μ.prod clockMeasure`
are probability measures, so `Prod.fst` and `Prod.snd` are independent under `μ.prod clockMeasure`,
the upper tail probability `{p | a < p.2}` equals `ENNReal.ofReal (Real.exp (-(a : ℝ)))`, and
the shift equation `Z (θ s ω, ξ - s) = Z (ω, ξ) - s` holds definitionally.
-/

namespace OMA.P_mo_237367

open MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma isProbabilityMeasure_clockMeasure :
    IsProbabilityMeasure OMA.S_mo_237367.clockMeasure := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  exact Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable

private lemma preimage_toNNReal_Ioi (a : ℝ≥0) :
    Real.toNNReal ⁻¹' Set.Ioi a = Set.Ioi (a : ℝ) := by
  ext r
  simp only [Set.mem_preimage, Set.mem_Ioi]
  by_cases hr : 0 ≤ r
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr]
  · have hr' : r ≤ 0 := le_of_not_ge hr
    rw [Real.toNNReal_of_nonpos hr']
    constructor
    · intro h
      exact absurd (NNReal.coe_lt_coe.mpr h) (not_lt_of_ge a.coe_nonneg)
    · intro h
      exfalso
      have ha : (0 : ℝ) ≤ (a : ℝ) := a.coe_nonneg
      linarith

private lemma clockMeasure_Ioi (a : ℝ≥0) :
    OMA.S_mo_237367.clockMeasure (Set.Ioi a) = ENNReal.ofReal (Real.exp (-(a : ℝ))) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  rw [OMA.S_mo_237367.clockMeasure,
    Measure.map_apply measurable_real_toNNReal measurableSet_Ioi,
    preimage_toNNReal_Ioi a, ← Set.compl_Iic,
    measure_compl measurableSet_Iic (measure_ne_top (expMeasure (1 : ℝ)) (Set.Iic (a : ℝ)))]
  have hcdf : cdf (expMeasure (1 : ℝ)) (a : ℝ) = 1 - Real.exp (-(a : ℝ)) := by
    rw [cdf_expMeasure_eq zero_lt_one (a : ℝ), if_pos a.coe_nonneg, one_mul]
  have hIic_real : (expMeasure (1 : ℝ)).real (Set.Iic (a : ℝ)) = 1 - Real.exp (-(a : ℝ)) := by
    rw [← cdf_eq_real, hcdf]
  have hIic : (expMeasure (1 : ℝ)) (Set.Iic (a : ℝ)) =
      ENNReal.ofReal (1 - Real.exp (-(a : ℝ))) := by
    rw [← hIic_real, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hnonneg : 0 ≤ 1 - Real.exp (-(a : ℝ)) := by
    have hexp : Real.exp (-(a : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr a.coe_nonneg)
    linarith
  rw [measure_univ, hIic, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hnonneg]
  ring_nf

private lemma indepFun_fst_snd_prod {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (hμ : IsProbabilityMeasure μ) :
    IndepFun (Prod.fst : Ω × ℝ≥0 → Ω) Prod.snd (μ.prod OMA.S_mo_237367.clockMeasure) := by
  have : IsProbabilityMeasure μ := hμ
  have : IsProbabilityMeasure OMA.S_mo_237367.clockMeasure := isProbabilityMeasure_clockMeasure
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have hinter : (Prod.fst : Ω × ℝ≥0 → Ω) ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t := by
    ext ⟨_, _⟩
    simp
  have hfst : (Prod.fst : Ω × ℝ≥0 → Ω) ⁻¹' s = s ×ˢ Set.univ := by
    ext ⟨_, _⟩
    simp
  have hsnd : (Prod.snd : Ω × ℝ≥0 → ℝ≥0) ⁻¹' t = Set.univ ×ˢ t := by
    ext ⟨_, _⟩
    simp
  rw [hinter, hfst, hsnd, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

private lemma prod_tail_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (hμ : IsProbabilityMeasure μ) (a : ℝ≥0) :
    (μ.prod OMA.S_mo_237367.clockMeasure) {p : Ω × ℝ≥0 | a < p.2} =
      ENNReal.ofReal (Real.exp (-(a : ℝ))) := by
  have : IsProbabilityMeasure μ := hμ
  have : IsProbabilityMeasure OMA.S_mo_237367.clockMeasure := isProbabilityMeasure_clockMeasure
  have hset : {p : Ω × ℝ≥0 | a < p.2} = Set.univ ×ˢ Set.Ioi a := by
    ext ⟨_, _⟩
    simp
  rw [hset, Measure.prod_prod, measure_univ, one_mul, clockMeasure_Ioi a]

end OMA.P_mo_237367

/-- Proves that `Prod.snd` satisfies measurability, independence from `Prod.fst` under
`μ.prod clockMeasure` for every probability measure `μ`, the unit-rate exponential survival
probability, and shift equivariance `Z (θ s ω, ξ - s) = Z (ω, ξ) - s`. -/
theorem OMA.solution : type_of% @OMA.S_mo_237367.main := by
  intro Ω _ θ
  refine ⟨Prod.snd, measurable_snd, ?_, ?_⟩
  · intro μ hμ
    exact ⟨OMA.P_mo_237367.indepFun_fst_snd_prod μ hμ,
      OMA.P_mo_237367.prod_tail_eq μ hμ⟩
  · intro s ω ξ
    rfl
