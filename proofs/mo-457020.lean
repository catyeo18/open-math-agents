import OMAStatements.S_mo_457020
import Mathlib

/-!
# Proof for mo-457020: Radial non-integrability near r = 1

On `(1/2, 1)`, `r ^ (2 * k + 1) / (1 - r ^ 2)` is bounded below by
`((1/2) ^ (2 * k + 1) / 2) * (1 - r)⁻¹`. If it were interval integrable on
`[1/2, 1]`, comparison and the substitution `u = 1 - r` would make `u⁻¹`
interval integrable on `[0, 1/2]`, contradicting `intervalIntegrable_inv_iff`.
-/

/-- Proof of `OMA.S_mo_457020.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_457020.main := by
  intro k hf
  have hle : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hf_ioc : MeasureTheory.IntegrableOn (fun r : ℝ => r ^ (2 * k + 1) / (1 - r ^ 2))
      (Set.Ioc (1 / 2) 1) MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hf
  have hf_ioo : MeasureTheory.IntegrableOn (fun r : ℝ => r ^ (2 * k + 1) / (1 - r ^ 2))
      (Set.Ioo (1 / 2) 1) MeasureTheory.volume :=
    hf_ioc.mono_set Set.Ioo_subset_Ioc_self
  set c : ℝ := (1 / 2 : ℝ) ^ (2 * k + 1) / 2
  have hc_pos : 0 < c := by positivity
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun r : ℝ => c * (1 - r)⁻¹)
      (MeasureTheory.volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)) :=
    (measurable_const.mul ((measurable_const.sub measurable_id).inv)).aestronglyMeasurable
  have hbound : ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)),
      ‖c * (1 - r)⁻¹‖ ≤ r ^ (2 * k + 1) / (1 - r ^ 2) := by
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr ?_
    refine Filter.Eventually.of_forall fun r hr => ?_
    rcases hr with ⟨hr1, hr2⟩
    have hr0 : 0 ≤ r := by linarith
    have h1mr : 0 < 1 - r := sub_pos.mpr hr2
    have h1pr_pos : 0 < 1 + r := by linarith
    have h1pr_le : 1 + r ≤ 2 := by linarith
    have h1mr2_pos : 0 < 1 - r ^ 2 := by
      have : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      rw [this]
      exact mul_pos h1mr h1pr_pos
    have h1mr2_le : 1 - r ^ 2 ≤ 2 * (1 - r) := by
      have : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      rw [this]
      nlinarith
    have hpow : (1 / 2 : ℝ) ^ (2 * k + 1) ≤ r ^ (2 * k + 1) :=
      pow_le_pow_left₀ (by norm_num) hr1.le _
    have h1 : 0 ≤ c * (1 - r)⁻¹ := mul_nonneg hc_pos.le (inv_nonneg.mpr h1mr.le)
    rw [Real.norm_of_nonneg h1]
    have h2mr : 0 < 2 * (1 - r) := by linarith
    have hinv : (2 * (1 - r))⁻¹ ≤ (1 - r ^ 2)⁻¹ :=
      (inv_le_inv₀ h2mr h1mr2_pos).mpr h1mr2_le
    calc
      c * (1 - r)⁻¹ = (1 / 2 : ℝ) ^ (2 * k + 1) * (2 * (1 - r))⁻¹ := by
        dsimp [c]
        rw [mul_inv]
        ring
      _ ≤ r ^ (2 * k + 1) * (1 - r ^ 2)⁻¹ :=
        mul_le_mul hpow hinv (by positivity) (pow_nonneg hr0 _)
      _ = r ^ (2 * k + 1) / (1 - r ^ 2) := (div_eq_mul_inv _ _).symm
  have hg_ioo : MeasureTheory.IntegrableOn (fun r : ℝ => c * (1 - r)⁻¹)
      (Set.Ioo (1 / 2) 1) MeasureTheory.volume :=
    MeasureTheory.Integrable.mono' hf_ioo hmeas hbound
  have hinv_ioo : MeasureTheory.IntegrableOn (fun r : ℝ => (1 - r)⁻¹)
      (Set.Ioo (1 / 2) 1) MeasureTheory.volume :=
    MeasureTheory.IntegrableOn.congr_fun (hg_ioo.const_mul c⁻¹)
      (fun r _ => by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul])
      measurableSet_Ioo
  have hinv_ioc : MeasureTheory.IntegrableOn (fun r : ℝ => (1 - r)⁻¹)
      (Set.Ioc (1 / 2) 1) MeasureTheory.volume :=
    hinv_ioo.congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc.symm
  have hinv_int : IntervalIntegrable (fun r : ℝ => (1 - r)⁻¹) MeasureTheory.volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr hinv_ioc
  have hu_int : IntervalIntegrable (fun u : ℝ => u⁻¹) MeasureTheory.volume 0 (1 / 2) := by
    have hsub := hinv_int.comp_sub_left 1
    have hfn : (fun u : ℝ => (1 - (1 - u))⁻¹) = (fun u : ℝ => u⁻¹) := by
      ext u
      simp
    rw [hfn] at hsub
    have h1 : (1 - 1 : ℝ) = 0 := by norm_num
    have h2 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [h1, h2] at hsub
    exact hsub.symm
  rw [intervalIntegrable_inv_iff] at hu_int
  norm_num at hu_int
