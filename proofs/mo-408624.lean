import OMAStatements.S_mo_408624
open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_408624.main := by
  intro Ω _ dx n stat carrier theta psi hstat hcar μ
  have hρ : Measurable fun x => ENNReal.ofReal (Real.exp (carrier x)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hcar)
  have hg : Measurable fun z : Fin n → ℝ => OMA.S_mo_408624.tilt theta psi z := by
    unfold OMA.S_mo_408624.tilt
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    refine Measurable.sub ?_ measurable_const
    exact Finset.measurable_sum _ fun i _ => (measurable_const.mul (measurable_pi_apply i))
  refine ⟨fun S hS => ?_, ?_⟩
  · simp only [μ]
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS)]
  · ext s hs
    have hA : MeasurableSet (stat ⁻¹' s) := hstat hs
    rw [withDensity_apply _ hs]
    simp only [μ]
    rw [setLIntegral_map hs hg hstat, Measure.map_apply hstat hs, withDensity_apply _ hA,
      restrict_withDensity hA,
      lintegral_withDensity_eq_lintegral_mul _ hρ (show Measurable fun x => OMA.S_mo_408624.tilt theta psi (stat x) from hg.comp hstat)]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, OMA.S_mo_408624.tilt]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
