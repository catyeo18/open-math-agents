import OMAStatements.S_mo_93897

/-!
# Left invariant mean from a left Følner sequence

We prove `OMA.S_mo_93897.main` by taking an ultralimit along an ultrafilter extending `atTop`
of the normalized integrals `(μ.real (S n))⁻¹ * ∫ x in S n, f x ∂μ`.
-/

namespace OMA.P_mo_93897

open Filter Set MeasureTheory
open scoped Pointwise symmDiff Topology
open OMA.S_mo_93897

theorem main_impl :
    ∀ (G : Type*) [Group G] [MeasurableSpace G] [MeasurableMul G]
      (μ : Measure G) [μ.IsMulLeftInvariant] (S : ℕ → Set G),
      (∀ n, MeasurableSet (S n) ∧ 0 < μ (S n) ∧ μ (S n) < ⊤) →
      (∀ g : G, Tendsto (fun n => μ.real ((g • S n) ∆ S n) / μ.real (S n)) atTop (𝓝 0)) →
      ∃ mean : (G → ℝ) → ℝ,
        mean 1 = 1 ∧
        (∀ f g : G → ℝ, boundedMeasurable f → boundedMeasurable g →
          mean (f + g) = mean f + mean g) ∧
        (∀ (c : ℝ) (f : G → ℝ), boundedMeasurable f → mean (c • f) = c * mean f) ∧
        (∀ f : G → ℝ, boundedMeasurable f → (∀ x, 0 ≤ f x) → 0 ≤ mean f) ∧
        (∀ (g : G) (f : G → ℝ), boundedMeasurable f → mean (fun x => f (g * x)) = mean f) ∧
        (∀ f g : G → ℝ, boundedMeasurable f → boundedMeasurable g →
          f =ᵐ[μ] g → mean f = mean g) := by
  intro G _ _ _ μ _ S hS hFolner
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let M : (G → ℝ) → ℕ → ℝ := fun f n => (μ.real (S n))⁻¹ * ∫ x in S n, f x ∂μ
  let mean : (G → ℝ) → ℝ := fun f => limUnder (𝒰 : Filter ℕ) (M f)
  have hμ_pos : ∀ n, 0 < μ.real (S n) := fun n =>
    ENNReal.toReal_pos (hS n).2.1.ne' (hS n).2.2.ne
  have hμ_ne_top : ∀ n, μ (S n) ≠ ⊤ := fun n => (hS n).2.2.ne
  have hint_set : ∀ (f : G → ℝ) (A : Set G), boundedMeasurable f → MeasurableSet A →
      μ A ≠ ⊤ → IntegrableOn f A μ := by
    intro f A ⟨hf_m, C, hf_C⟩ _ hA_fin
    exact Measure.integrableOn_of_bounded hA_fin hf_m.aestronglyMeasurable
      (ae_of_all _ fun x => hf_C x)
  have hsmul_meas : ∀ (g : G) (n : ℕ), MeasurableSet (g • S n) := by
    intro g n
    have heq : g • S n = (fun x : G => g⁻¹ * x) ⁻¹' S n := by
      ext x
      exact Set.mem_smul_set_iff_inv_smul_mem
    rw [heq]
    exact (hS n).1.preimage (measurable_const_mul g⁻¹)
  have hsmul_measure : ∀ (g : G) (n : ℕ), μ (g • S n) = μ (S n) := by
    intro g n
    have heq : g • S n = (fun x : G => g⁻¹ * x) ⁻¹' S n := by
      ext x
      exact Set.mem_smul_set_iff_inv_smul_mem
    rw [heq]
    exact measure_preimage_mul μ g⁻¹ (S n)
  have hM_bound : ∀ (f : G → ℝ) (C : ℝ), (∀ x, ‖f x‖ ≤ C) → Measurable f →
      ∀ n, ‖M f n‖ ≤ C := by
    intro f C hf_C hf_m n
    have hpos := hμ_pos n
    have hint_f : IntegrableOn f (S n) μ :=
      hint_set f (S n) ⟨hf_m, C, hf_C⟩ (hS n).1 (hμ_ne_top n)
    have hint_C : IntegrableOn (fun _ : G => C) (S n) μ :=
      integrableOn_const (hμ_ne_top n)
    have hnorm : ‖∫ x in S n, f x ∂μ‖ ≤ ∫ x in S n, C ∂μ := by
      refine le_trans (norm_integral_le_integral_norm f) ?_
      refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) hint_C ?_
      exact ae_of_all _ fun x => hf_C x
    have hconst : ∫ _ in S n, C ∂μ = μ.real (S n) * C := by
      rw [setIntegral_const, smul_eq_mul]
    rw [hconst] at hnorm
    change ‖(μ.real (S n))⁻¹ * ∫ x in S n, f x ∂μ‖ ≤ C
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc
      (μ.real (S n))⁻¹ * ‖∫ x in S n, f x ∂μ‖ ≤ (μ.real (S n))⁻¹ * (μ.real (S n) * C) := by
        exact mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hpos.le)
      _ = C := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have hmean_tendsto : ∀ f : G → ℝ, boundedMeasurable f →
      Tendsto (M f) (𝒰 : Filter ℕ) (𝓝 (mean f)) := by
    intro f ⟨hf_m, C, hf_C⟩
    have hmem : ∀ n, M f n ∈ Set.Icc (-C) C := fun n => by
      have hb := hM_bound f C hf_C hf_m n
      rw [Real.norm_eq_abs, abs_le] at hb
      exact hb
    rcases isCompact_Icc.ultrafilter_le_nhds' (𝒰.map (M f))
        (Filter.mem_map.mpr (Eventually.of_forall hmem)) with ⟨y, _, hy⟩
    exact tendsto_nhds_limUnder ⟨y, hy⟩
  refine ⟨mean, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hM1 : M 1 = fun _ => (1 : ℝ) := by
      funext n
      have hpos := hμ_pos n
      dsimp [M]
      rw [setIntegral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ hpos.ne']
    change limUnder (𝒰 : Filter ℕ) (M 1) = 1
    rw [hM1]
    exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨1, tendsto_const_nhds⟩) tendsto_const_nhds
  · intro f g hf hg
    have hMadd : M (f + g) = fun n => M f n + M g n := by
      funext n
      have hf_int := hint_set f (S n) hf (hS n).1 (hμ_ne_top n)
      have hg_int := hint_set g (S n) hg (hS n).1 (hμ_ne_top n)
      dsimp [M]
      rw [integral_add hf_int hg_int, mul_add]
    have ht1 : Tendsto (M (f + g)) (𝒰 : Filter ℕ) (𝓝 (mean (f + g))) :=
      hmean_tendsto (f + g) ⟨hf.1.add hg.1, by
        rcases hf.2 with ⟨C₁, hC₁⟩
        rcases hg.2 with ⟨C₂, hC₂⟩
        exact ⟨C₁ + C₂, fun x => le_trans (norm_add_le _ _) (add_le_add (hC₁ x) (hC₂ x))⟩⟩
    have ht2 : Tendsto (fun n => M f n + M g n) (𝒰 : Filter ℕ) (𝓝 (mean f + mean g)) :=
      (hmean_tendsto f hf).add (hmean_tendsto g hg)
    rw [hMadd] at ht1
    exact tendsto_nhds_unique ht1 ht2
  · intro c f hf
    have hMsmul : M (c • f) = fun n => c * M f n := by
      funext n
      dsimp [M]
      rw [integral_const_mul]
      ring
    have ht1 : Tendsto (M (c • f)) (𝒰 : Filter ℕ) (𝓝 (mean (c • f))) :=
      hmean_tendsto (c • f) ⟨measurable_const.smul hf.1, by
        rcases hf.2 with ⟨C, hC⟩
        exact ⟨‖c‖ * C, fun x => by
          simpa [norm_smul] using mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)⟩⟩
    have ht2 : Tendsto (fun n => c * M f n) (𝒰 : Filter ℕ) (𝓝 (c * mean f)) :=
      (hmean_tendsto f hf).const_mul c
    rw [hMsmul] at ht1
    exact tendsto_nhds_unique ht1 ht2
  · intro f hf hf_nonneg
    have hM_nonneg : ∀ n, 0 ≤ M f n := fun n =>
      mul_nonneg (inv_nonneg.mpr (hμ_pos n).le) (setIntegral_nonneg (hS n).1 fun x _ => hf_nonneg x)
    exact ge_of_tendsto (hmean_tendsto f hf) (Eventually.of_forall hM_nonneg)
  · intro g f hf
    rcases hf with ⟨hf_m, C, hf_C⟩
    have hf_trans : boundedMeasurable (fun x => f (g * x)) :=
      ⟨hf_m.comp (measurable_const_mul g), C, fun x => hf_C (g * x)⟩
    have hdiff_bound : ∀ n, ‖M (fun x => f (g * x)) n - M f n‖ ≤
        C * (μ.real ((g • S n) ∆ S n) / μ.real (S n)) := by
      intro n
      have hpos := hμ_pos n
      have hfin_gs : μ (g • S n) ≠ ⊤ := by
        rw [hsmul_measure g n]
        exact hμ_ne_top n
      have hint_s : IntegrableOn f (S n) μ := hint_set f (S n) ⟨hf_m, C, hf_C⟩ (hS n).1 (hμ_ne_top n)
      have hint_gs : IntegrableOn f (g • S n) μ :=
        hint_set f (g • S n) ⟨hf_m, C, hf_C⟩ (hsmul_meas g n) hfin_gs
      have hint_ind_s : Integrable ((S n).indicator f) μ :=
        (integrable_indicator_iff (hS n).1).mpr hint_s
      have hint_ind_gs : Integrable ((g • S n).indicator f) μ :=
        (integrable_indicator_iff (hsmul_meas g n)).mpr hint_gs
      have htrans_int : (∫ x in S n, f (g * x) ∂μ) = ∫ y in g • S n, f y ∂μ := by
        rw [← integral_indicator (hS n).1, ← integral_indicator (hsmul_meas g n)]
        have hind : (S n).indicator (fun x => f (g * x)) =
            fun x => (g • S n).indicator f (g * x) := by
          ext x
          by_cases hx : x ∈ S n
          · have hgx : g * x ∈ g • S n := Set.smul_mem_smul_set hx
            simp [Set.indicator_of_mem hx, Set.indicator_of_mem hgx]
          · have hgx : g * x ∉ g • S n := by
              intro hmem
              rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, inv_mul_cancel_left] at hmem
              exact hx hmem
            simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hgx]
        rw [hind]
        exact integral_mul_left_eq_self ((g • S n).indicator f) g
      have hsymm_meas : MeasurableSet ((g • S n) ∆ S n) :=
        ((hsmul_meas g n).diff (hS n).1).union ((hS n).1.diff (hsmul_meas g n))
      have hsymm_fin : μ ((g • S n) ∆ S n) ≠ ⊤ := by
        refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin_gs, hμ_ne_top n⟩) ?_
        calc
          μ ((g • S n) ∆ S n) ≤ μ ((g • S n) ∪ S n) := measure_mono symmDiff_subset_union
          _ ≤ μ (g • S n) + μ (S n) := measure_union_le _ _
      have hint_C_symm : Integrable (((g • S n) ∆ S n).indicator (fun _ => C)) μ :=
        (integrable_indicator_iff hsymm_meas).mpr (integrableOn_const hsymm_fin)
      have hpt : ∀ y : G, ‖(g • S n).indicator f y - (S n).indicator f y‖ ≤
          ((g • S n) ∆ S n).indicator (fun _ => C) y := by
        intro y
        by_cases h₁ : y ∈ g • S n <;> by_cases h₂ : y ∈ S n
        · have hy : y ∉ (g • S n) ∆ S n := by simp [Set.mem_symmDiff, h₁, h₂]
          simp [Set.indicator_of_mem h₁, Set.indicator_of_mem h₂, Set.indicator_of_notMem hy]
        · have hy : y ∈ (g • S n) ∆ S n := by simp [Set.mem_symmDiff, h₁, h₂]
          simpa [Set.indicator_of_mem h₁, Set.indicator_of_notMem h₂, Set.indicator_of_mem hy] using
            hf_C y
        · have hy : y ∈ (g • S n) ∆ S n := by simp [Set.mem_symmDiff, h₁, h₂]
          simpa [Set.indicator_of_notMem h₁, Set.indicator_of_mem h₂, Set.indicator_of_mem hy] using
            hf_C y
        · have hy : y ∉ (g • S n) ∆ S n := by simp [Set.mem_symmDiff, h₁, h₂]
          simp [Set.indicator_of_notMem h₁, Set.indicator_of_notMem h₂, Set.indicator_of_notMem hy]
      have hint_diff : ‖∫ y in g • S n, f y ∂μ - ∫ y in S n, f y ∂μ‖ ≤
          C * μ.real ((g • S n) ∆ S n) := by
        rw [← integral_indicator (hsmul_meas g n), ← integral_indicator (hS n).1,
          ← integral_sub hint_ind_gs hint_ind_s]
        calc
          ‖∫ y, ((g • S n).indicator f y - (S n).indicator f y) ∂μ‖
              ≤ ∫ y, ‖(g • S n).indicator f y - (S n).indicator f y‖ ∂μ :=
            norm_integral_le_integral_norm _
          _ ≤ ∫ y, ((g • S n) ∆ S n).indicator (fun _ => C) y ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) hint_C_symm
              (ae_of_all _ hpt)
          _ = C * μ.real ((g • S n) ∆ S n) := by
            rw [integral_indicator hsymm_meas, setIntegral_const, smul_eq_mul, mul_comm]
      change ‖(μ.real (S n))⁻¹ * ∫ x in S n, f (g * x) ∂μ -
          (μ.real (S n))⁻¹ * ∫ x in S n, f x ∂μ‖ ≤ _
      rw [htrans_int, ← mul_sub, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      calc
        (μ.real (S n))⁻¹ * ‖∫ y in g • S n, f y ∂μ - ∫ y in S n, f y ∂μ‖
            ≤ (μ.real (S n))⁻¹ * (C * μ.real ((g • S n) ∆ S n)) :=
          mul_le_mul_of_nonneg_left hint_diff (inv_nonneg.mpr hpos.le)
        _ = C * (μ.real ((g • S n) ∆ S n) / μ.real (S n)) := by ring
    have hzero_top : Tendsto (fun n => C * (μ.real ((g • S n) ∆ S n) / μ.real (S n)))
        atTop (𝓝 0) := by
      simpa using (hFolner g).const_mul C
    have hdiff_zero : Tendsto (fun n => M (fun x => f (g * x)) n - M f n)
        (𝒰 : Filter ℕ) (𝓝 0) :=
      (squeeze_zero_norm hdiff_bound hzero_top).mono_left h𝒰
    have hdiff_lim : Tendsto (fun n => M (fun x => f (g * x)) n - M f n)
        (𝒰 : Filter ℕ) (𝓝 (mean (fun x => f (g * x)) - mean f)) :=
      (hmean_tendsto (fun x => f (g * x)) hf_trans).sub (hmean_tendsto f ⟨hf_m, C, hf_C⟩)
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hdiff_zero)
  · intro f g _ _ hfg
    have hMeq : M f = M g := by
      funext n
      dsimp [M]
      rw [setIntegral_congr_ae (hS n).1 (hfg.mono fun x hx _ => hx)]
    dsimp [mean]
    rw [hMeq]

end OMA.P_mo_93897

theorem OMA.solution : type_of% @OMA.S_mo_93897.main :=
  OMA.P_mo_93897.main_impl
