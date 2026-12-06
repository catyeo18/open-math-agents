import OMAStatements.S_arxiv_1905_00383
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00383.main := by
  intro Ω m₀ μ _ F G E A H hF hG hE hH hAF hAG htrace f
  have hG' : G ⊔ MeasurableSpace.generateFrom {E} ≤ m₀ :=
    sup_le hG (MeasurableSpace.generateFrom_le (by
      intro t ht
      rw [Set.mem_singleton_iff] at ht
      exact ht ▸ hE))
  have hEG' : MeasurableSet[G ⊔ MeasurableSpace.generateFrom {E}] E :=
    (le_sup_right : MeasurableSpace.generateFrom {E} ≤ G ⊔ MeasurableSpace.generateFrom {E}) E
      (MeasurableSpace.measurableSet_generateFrom rfl)
  have hfint : Integrable f μ := (integrable_const (1 : ℝ)).indicator (hH.inter hE)
  have hfE : E.indicator f = f := by
    simp only [f]
    rw [Set.indicator_indicator]
    congr 1
    ext x
    simp [and_comm]
  have hg : μ[f|G ⊔ MeasurableSpace.generateFrom {E}] =ᵐ[μ]
      E.indicator (μ[f|G ⊔ MeasurableSpace.generateFrom {E}]) := by
    have := condExp_indicator hfint hEG'
    rw [hfE] at this
    exact this
  have key : μ[μ[f|G ⊔ MeasurableSpace.generateFrom {E}]|F] =ᵐ[μ] μ[f|F] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hF hfint
      (fun s _ _ => integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro s hs _
    rw [setIntegral_condExp hF integrable_condExp hs]
    rw [integral_congr_ae (ae_restrict_of_ae hg)]
    rw [setIntegral_indicator hE]
    rw [setIntegral_condExp hG' hfint (htrace s hs)]
    rw [← setIntegral_indicator hE, hfE]
  exact key.indicator
