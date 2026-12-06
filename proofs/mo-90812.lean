import OMAStatements.S_mo_90812
import Mathlib

/-!
Disintegrate the push-forward ρ of μ under x ↦ (g x, x) on ℝ × A with respect to its first
marginal, which is μ.map g. The conditional kernel κ = ρ.condKernel is Markov. The integral
formula is the disintegration formula for p ↦ f p.2 (bounded, hence integrable). The set
{p | g p.2 ≠ p.1} is ρ-null, so the disintegration of its measure shows that
κ r {g ≠ r} = 0 for almost every r, i.e. κ r {g = r} = 1.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_90812.main := by
  intro A _ _ _ μ _ g hg
  have hφ : Measurable (fun x : A => (g x, x)) := hg.prodMk measurable_id
  let ρ : Measure (ℝ × A) := μ.map (fun x => (g x, x))
  have _ : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (μ.map fun x => (g x, x)))
  have hfst : ρ.fst = μ.map g := Measure.fst_map_prodMk measurable_id
  refine ⟨ρ.condKernel, inferInstance, ?_, ?_⟩
  · have hS : MeasurableSet {p : ℝ × A | g p.2 = p.1} :=
      measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst
    have h0 : ρ ({p : ℝ × A | g p.2 = p.1}ᶜ) = 0 := by
      show Measure.map (fun x => (g x, x)) μ _ = 0
      rw [Measure.map_apply hφ hS.compl]
      have he : (fun x : A => (g x, x)) ⁻¹' {p : ℝ × A | g p.2 = p.1}ᶜ = ∅ := by
        ext x
        simp
      rw [he, measure_empty]
    rw [← Measure.lintegral_condKernel_mem hS.compl] at h0
    have h1 := (lintegral_eq_zero_iff
      (f := fun x => ρ.condKernel x {y | (x, y) ∈ {p : ℝ × A | g p.2 = p.1}ᶜ})
      (Kernel.measurable_kernel_prodMk_left (κ := ρ.condKernel) hS.compl)).1 h0
    rw [← hfst]
    filter_upwards [h1] with r hr
    have hm : MeasurableSet {x | g x = r} := hg (measurableSet_singleton r)
    exact (prob_compl_eq_zero_iff hm).1 hr
  · intro f hf ⟨C, hC⟩
    have hint : Integrable (fun p : ℝ × A => f p.2) ρ :=
      Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hC p.2)
    rw [← hfst]
    calc ∫ x, f x ∂μ = ∫ p, f p.2 ∂ρ :=
          (integral_map hφ.aemeasurable (hf.comp measurable_snd).aestronglyMeasurable).symm
      _ = _ := (Measure.integral_condKernel hint).symm
