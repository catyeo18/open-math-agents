import OMAStatements.S_mo_397000
import Mathlib

theorem YN1 (X : Type) [MetricSpace X] (ε : ℝ) : 1 ≤ OMA.S_mo_397000.openCoveringNumber X ε := by
  unfold OMA.S_mo_397000.openCoveringNumber
  exact le_iInf fun n => le_iInf fun hn => le_iInf fun _ => by exact_mod_cast hn

open MeasureTheory Metric Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_397000.main := by
  intro X _ _ _ _ _ r hr
  refine ⟨⟨fun ⟨C, hC, hN⟩ => ?_, fun h => ⟨1, one_pos, fun ε hε => ?_⟩⟩, ?_⟩
  · intro x ε hε
    by_contra hne
    haveI := Measure.nullSingletonClass_hausdorff X hr
    have hT := tendsto_measure_biInter_gt (μ := μH[r]) (s := fun δ : ℝ => ball x δ) (a := 0)
      (fun δ _ => measurableSet_ball.nullMeasurableSet)
      (fun i j _ hij => ball_subset_ball hij) ⟨ε, hε, hne⟩
    have hI : (⋂ δ > (0:ℝ), ball x δ) = {x} := by
      ext y
      simp only [Set.mem_iInter, Metric.mem_ball, Set.mem_singleton_iff]
      constructor
      · intro h
        by_contra hyx
        have := h (dist y x) (dist_pos.2 hyx)
        linarith
      · rintro rfl δ hδ
        simpa using hδ
    rw [hI, measure_singleton] at hT
    have hT2 := ENNReal.Tendsto.const_mul hT (Or.inr (ENNReal.coe_ne_top (r := C)))
    rw [mul_zero] at hT2
    have hev : ∀ᶠ δ in 𝓝[>] (0:ℝ), 1 ≤ (C : ENNReal) * (μH[r] ∘ fun δ : ℝ => ball x δ) δ := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (YN1 X δ).trans ((hN δ hδ).trans (by gcongr; exact iInf_le _ x))
    have := ge_of_tendsto hT2 hev
    simp at this
  · rw [show (⨅ x : X, μH[r] (ball x ε)) = ⊤ from iInf_eq_top.2 (fun x => h x ε hε)]
    simp
  · rintro ⟨κ, ε₀, hκ, hε₀, hb⟩
    have hc : Tendsto (fun ε : ℝ => κ * ε ^ r) (𝓝[>] 0) (𝓝 0) := by
      have hca : ContinuousAt (fun ε : ℝ => κ * ε ^ r) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 0 r (Or.inr hr.le))
      have h0 : κ * (0:ℝ) ^ r = 0 := by rw [Real.zero_rpow hr.ne', mul_zero]
      have := hca.tendsto
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), κ * ε ^ r < 1 / 2 ∧ ε ∈ Set.Ioo 0 ε₀ :=
      (hc.eventually (gt_mem_nhds (by norm_num))).and (Ioo_mem_nhdsGT hε₀)
    obtain ⟨ε, h1, h2⟩ := hev.exists
    have h3 := (YN1 X ε).trans (hb ε h2)
    have h4 : ENNReal.ofReal (κ * ε ^ r) < 1 := by
      rw [ENNReal.ofReal_lt_one]; linarith
    exact absurd h3 (not_le.2 h4)
