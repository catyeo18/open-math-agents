import OMAStatements.S_mo_419577
import Mathlib

/-!
# Disproof of L_p embedding for general quasi-Banach function spaces on [0, 1]

We refute `OMA.S_mo_419577.main` by taking the weighted L¹ space
`X = L¹([0, 1], w(x) dx)` with `w(x) = exp(-x⁻¹)` for `x > 0` (`w(x) = 0` for `x ≤ 0`)
and norm `N f = ∫ x, |f x| * w x ∂μ01`. Since `0 < w x ≤ 1` on `(0, 1]`, `(X, N)` is a
Banach function lattice on `[0, 1]` containing `1`, complete via isometry into `Lp ℝ 1 μ01`
of `f ↦ f * w`. However `f₀(x) = exp((2x)⁻¹)` lies in `X` (`|f₀ x| * w x ≤ 1`) while
`‖f₀ x‖ ^ p ≥ (p / 2) * x⁻¹` on `(0, 1]`, so `f₀ ∉ L_p[0, 1]` for every `p > 0`.
-/

namespace OMA.P_mo_419577

open OMA.S_mo_419577 Filter MeasureTheory

noncomputable def w (x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-(x⁻¹)) else 0

lemma w_measurable : Measurable w :=
  Measurable.ite measurableSet_Ioi (Real.measurable_exp.comp measurable_inv.neg) measurable_const

lemma w_nonneg (x : ℝ) : 0 ≤ w x := by
  by_cases hx : 0 < x <;> simp [w, hx, (Real.exp_pos _).le]

lemma w_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < w x := by
  simp [w, hx, Real.exp_pos]

lemma w_le_one (x : ℝ) : w x ≤ 1 := by
  by_cases hx : 0 < x
  · simp [w, hx]
    positivity
  · simp [w, hx]

lemma w_pos_ae : ∀ᵐ x ∂μ01, 0 < w x := by
  rw [ae_iff]
  have hmeas : MeasurableSet {x : ℝ | ¬ 0 < w x} :=
    (measurableSet_lt measurable_const w_measurable).compl
  rw [Measure.restrict_apply hmeas]
  have hsub : {x : ℝ | ¬ 0 < w x} ∩ Set.Icc (0 : ℝ) 1 ⊆ {(0 : ℝ)} := by
    rintro x ⟨hxw, hx0, _⟩
    simp only [Set.mem_singleton_iff]
    by_contra hne
    exact hxw (w_pos_of_pos (lt_of_le_of_ne hx0 (Ne.symm hne)))
  exact le_antisymm ((measure_mono hsub).trans (by simp)) bot_le

lemma pos_of_w_pos {x : ℝ} (hx : 0 < w x) : 0 < x := by
  by_contra h
  simp [w, h] at hx

noncomputable def weightedSpace : Set (ℝ → ℝ) :=
  {f | AEStronglyMeasurable f μ01 ∧ Integrable (fun x => |f x| * w x) μ01}

noncomputable def weightedNorm (f : ℝ → ℝ) : ℝ :=
  ∫ x, |f x| * w x ∂μ01

lemma isFiniteMeasure_μ01 : IsFiniteMeasure μ01 := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

lemma mem_weightedSpace_integrable_mul {f : ℝ → ℝ} (hf : f ∈ weightedSpace) :
    Integrable (fun x => f x * w x) μ01 := by
  have hm : AEStronglyMeasurable (fun x => f x * w x) μ01 :=
    hf.1.mul w_measurable.aestronglyMeasurable
  refine hf.2.mono' hm (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w_nonneg x)]

lemma memLp_mul_of_mem {f : ℝ → ℝ} (hf : f ∈ weightedSpace) :
    MemLp (fun x => f x * w x) 1 μ01 :=
  memLp_one_iff_integrable.mpr (mem_weightedSpace_integrable_mul hf)

lemma weightedNorm_eq_norm_toLp {f : ℝ → ℝ} (hf : f ∈ weightedSpace) :
    weightedNorm f = ‖(memLp_mul_of_mem hf).toLp (fun x => f x * w x)‖ := by
  have hnorm : ‖(memLp_mul_of_mem hf).toLp (fun x => f x * w x)‖ =
      ∫ x, ‖f x * w x‖ ∂μ01 := by
    rw [Lp.norm_toLp]
    have h1 : eLpNorm (fun x => f x * w x) 1 μ01 =
        ∫⁻ x, ‖f x * w x‖ₑ ∂μ01 := eLpNorm_one_eq_lintegral_enorm
    rw [h1, ← ofReal_integral_norm_eq_lintegral_enorm (mem_weightedSpace_integrable_mul hf)]
    exact ENNReal.toReal_ofReal (integral_nonneg fun x => norm_nonneg _)
  rw [hnorm]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w_nonneg x)]

lemma weightedSpace_isQBFS : IsQBFS weightedSpace weightedNorm := by
  have : IsFiniteMeasure μ01 := isFiniteMeasure_μ01
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    exact hf.1
  · refine ⟨aestronglyMeasurable_zero, ?_⟩
    simp
  · intro f hf g hg
    refine ⟨hf.1.add hg.1, ?_⟩
    refine (hf.2.add hg.2).mono'
      ((continuous_abs.comp_aestronglyMeasurable (hf.1.add hg.1)).mul w_measurable.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (w_nonneg x))]
    exact (mul_le_mul_of_nonneg_right (abs_add_le (f x) (g x)) (w_nonneg x)).trans_eq
      (add_mul |f x| |g x| (w x))
  · intro c f hf
    refine ⟨hf.1.const_smul c, ?_⟩
    have hfun : (fun x => |(c • f) x| * w x) = (fun x => |c| * (|f x| * w x)) := by
      ext x
      simp [abs_mul, mul_assoc]
    rw [hfun]
    exact hf.2.const_mul |c|
  · intro f _
    exact integral_nonneg fun x => mul_nonneg (abs_nonneg _) (w_nonneg x)
  · intro f hf
    constructor
    · intro hN
      have hzero : (fun x => |f x| * w x) =ᵐ[μ01] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun x => mul_nonneg (abs_nonneg _) (w_nonneg x)) hf.2).mp hN
      filter_upwards [hzero, w_pos_ae] with x hxw hw
      have habs : |f x| = 0 := (mul_eq_zero.mp hxw).resolve_right hw.ne'
      exact abs_eq_zero.mp habs
    · intro hf0
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hf0] with x hx
      simp [hx]
  · intro c f _
    have hfun : (fun x => |(c • f) x| * w x) = (fun x => |c| * (|f x| * w x)) := by
      ext x
      simp [abs_mul, mul_assoc]
    simp only [weightedNorm, hfun]
    exact integral_const_mul |c| _
  · refine ⟨1, le_rfl, fun f hf g hg => ?_⟩
    rw [one_mul]
    have hsum : weightedNorm (f + g) ≤ ∫ x, (|f x| * w x + |g x| * w x) ∂μ01 := by
      refine integral_mono ?_ (hf.2.add hg.2) (fun x => ?_)
      · exact (hf.2.add hg.2).mono'
          ((continuous_abs.comp_aestronglyMeasurable (hf.1.add hg.1)).mul w_measurable.aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (w_nonneg y))]
            exact (mul_le_mul_of_nonneg_right (abs_add_le (f y) (g y)) (w_nonneg y)).trans_eq
              (add_mul |f y| |g y| (w y)))
      · exact (mul_le_mul_of_nonneg_right (abs_add_le (f x) (g x)) (w_nonneg x)).trans_eq
          (add_mul |f x| |g x| (w x))
    exact hsum.trans_eq (integral_add hf.2 hg.2)
  · intro f hf g hg_meas hg_le
    have hg_int : Integrable (fun x => |g x| * w x) μ01 := by
      refine hf.2.mono'
        ((continuous_abs.comp_aestronglyMeasurable hg_meas).mul w_measurable.aestronglyMeasurable) ?_
      filter_upwards [hg_le] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (w_nonneg x))]
      exact mul_le_mul_of_nonneg_right hx (w_nonneg x)
    refine ⟨⟨hg_meas, hg_int⟩, ?_⟩
    refine integral_mono_ae hg_int hf.2 ?_
    filter_upwards [hg_le] with x hx
    exact mul_le_mul_of_nonneg_right hx (w_nonneg x)
  · intro u hu hcauchy
    let Lseq : ℕ → Lp ℝ 1 μ01 := fun n => (memLp_mul_of_mem (hu n)).toLp (fun x => u n x * w x)
    have hdiff_mem : ∀ m n : ℕ, u m - u n ∈ weightedSpace := by
      intro m n
      have hneg : -u n ∈ weightedSpace := by
        have h1 : (-1 : ℝ) • u n = -u n := neg_one_smul ℝ (u n)
        rw [← h1]
        have hcs := (hu n).1.const_smul (-1 : ℝ)
        refine ⟨hcs, ?_⟩
        simpa [abs_neg] using (hu n).2
      have hadd := (hu m).1.add hneg.1
      refine ⟨hadd, ?_⟩
      refine ((hu m).2.add hneg.2).mono'
        ((continuous_abs.comp_aestronglyMeasurable hadd).mul w_measurable.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (w_nonneg x))]
      exact (mul_le_mul_of_nonneg_right (abs_add_le (u m x) (-u n x)) (w_nonneg x)).trans_eq
        (add_mul |u m x| |-u n x| (w x))
    have hdist_eq : ∀ m n : ℕ, dist (Lseq m) (Lseq n) = weightedNorm (u m - u n) := by
      intro m n
      rw [dist_eq_norm]
      have hsub : Lseq m - Lseq n =
          (memLp_mul_of_mem (hdiff_mem m n)).toLp (fun x => (u m - u n) x * w x) := by
        dsimp only [Lseq]
        have hfun : (fun x => u m x * w x) - (fun x => u n x * w x) =
            fun x => (u m - u n) x * w x := by
          ext x
          simp [sub_mul]
        rw [← MemLp.toLp_sub]
        simp_rw [hfun]
      rw [hsub, ← weightedNorm_eq_norm_toLp (hdiff_mem m n)]
    have hL_cauchy : CauchySeq Lseq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rcases hcauchy ε hε with ⟨M, hM⟩
      refine ⟨M, fun m hm n hn => ?_⟩
      rw [hdist_eq m n]
      exact hM m hm n hn
    rcases cauchySeq_tendsto_of_complete hL_cauchy with ⟨L, hL_tendsto⟩
    let g : ℝ → ℝ := fun x => if 0 < x then (L : ℝ → ℝ) x / w x else 0
    have hg_meas : AEStronglyMeasurable g μ01 := by
      refine (Measurable.ite measurableSet_Ioi ?_ measurable_const).aestronglyMeasurable
      exact (Lp.stronglyMeasurable L).measurable.div w_measurable
    have hgw_ae : (fun x => g x * w x) =ᵐ[μ01] (L : ℝ → ℝ) := by
      filter_upwards [w_pos_ae] with x hwx
      have hxp : 0 < x := pos_of_w_pos hwx
      simp [g, hxp, div_mul_cancel₀ _ hwx.ne']
    have hg_int : Integrable (fun x => |g x| * w x) μ01 := by
      have hL_abs : Integrable (fun x => |(L : ℝ → ℝ) x|) μ01 := (L1.integrable_coeFn L).abs
      refine hL_abs.congr ?_
      filter_upwards [hgw_ae, w_pos_ae] with x hxgw hwx
      rw [← abs_of_nonneg (w_nonneg x), ← abs_mul]
      exact congrArg abs hxgw.symm
    refine ⟨g, ⟨hg_meas, hg_int⟩, ?_⟩
    have hN_eq : ∀ n : ℕ, weightedNorm (u n - g) = ‖Lseq n - L‖ := by
      intro n
      have hL_sub_ae : (fun x => (u n - g) x * w x) =ᵐ[μ01] fun x => ⇑(Lseq n - L) x := by
        have h1 : (fun x => u n x * w x) =ᵐ[μ01] ⇑(Lseq n) :=
          (MemLp.coeFn_toLp (memLp_mul_of_mem (hu n))).symm
        filter_upwards [h1, Lp.coeFn_sub (Lseq n) L, hgw_ae] with x hx1 hx2 hxgw
        simp only [Pi.sub_apply, sub_mul]
        rw [hx2, Pi.sub_apply, hx1, hxgw]
      have hnormL : ‖Lseq n - L‖ = ∫ x, ‖⇑(Lseq n - L) x‖ ∂μ01 := by
        have hmem : MemLp (⇑(Lseq n - L)) 1 μ01 := Lp.memLp (Lseq n - L)
        have hcoe : hmem.toLp ⇑(Lseq n - L) = Lseq n - L := by
          ext1
          exact MemLp.coeFn_toLp hmem
        conv_lhs => rw [← hcoe, Lp.norm_toLp]
        rw [eLpNorm_one_eq_lintegral_enorm,
          ← ofReal_integral_norm_eq_lintegral_enorm (L1.integrable_coeFn (Lseq n - L))]
        exact ENNReal.toReal_ofReal (integral_nonneg fun x => norm_nonneg _)
      rw [hnormL]
      refine integral_congr_ae ?_
      filter_upwards [hL_sub_ae] with x hx
      rw [Real.norm_eq_abs, ← hx, abs_mul, abs_of_nonneg (w_nonneg x)]
    simp_rw [hN_eq]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hL_tendsto
  · refine ⟨aestronglyMeasurable_const, ?_⟩
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) μ01 := integrable_const 1
    refine h1.mono'
      ((continuous_abs.comp_aestronglyMeasurable aestronglyMeasurable_const).mul
        w_measurable.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_one, one_mul, abs_of_nonneg (w_nonneg x)]
    exact w_le_one x

noncomputable def f0 (x : ℝ) : ℝ :=
  if 0 < x then Real.exp ((2 * x)⁻¹) else 0

lemma f0_mem : f0 ∈ weightedSpace := by
  have : IsFiniteMeasure μ01 := isFiniteMeasure_μ01
  have hm : Measurable f0 :=
    Measurable.ite measurableSet_Ioi
      (Real.measurable_exp.comp (measurable_const.mul measurable_id).inv) measurable_const
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) μ01 := integrable_const 1
  refine h1.mono' (hm.abs.mul w_measurable).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (w_nonneg x))]
  by_cases hx : 0 < x
  · simp only [f0, w, hx, ↓reduceIte, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    rw [Real.exp_le_one_iff]
    have hpos : 0 < 2 * x := by linarith
    have hle : (2 * x)⁻¹ + -(x⁻¹) = -(2 * x)⁻¹ := by
      field_simp
      ring
    rw [hle]
    exact neg_nonpos.mpr (inv_nonneg.mpr hpos.le)
  · simp [f0, w, hx]

lemma f0_not_memLp {p : ℝ} (hp : 0 < p) : ¬ MemLp f0 (ENNReal.ofReal p) μ01 := by
  intro hmem
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hi : Integrable (fun x => ‖f0 x‖ ^ p) μ01 := by
    have h := hmem.integrable_norm_rpow hp0 hpt
    simpa [ENNReal.toReal_ofReal hp.le] using h
  have hi_Ioc : IntegrableOn (fun x => ‖f0 x‖ ^ p) (Set.Ioc 0 1) volume :=
    IntegrableOn.mono_set hi Set.Ioc_subset_Icc_self
  have hinv_Ioc : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc 0 1) volume := by
    have h2 : IntegrableOn (fun x : ℝ => (p / 2)⁻¹ * ‖f0 x‖ ^ p) (Set.Ioc 0 1) volume :=
      hi_Ioc.const_mul (p / 2)⁻¹
    refine h2.mono' measurable_inv.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
    have hx0 : 0 < x := hx.1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0)]
    have hexp : p / (2 * x) ≤ Real.exp (p / (2 * x)) := by
      have h := Real.add_one_le_exp (p / (2 * x))
      linarith
    have hf0p : ‖f0 x‖ ^ p = Real.exp (p / (2 * x)) := by
      simp only [f0, hx0, ↓reduceIte, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        ← Real.exp_mul]
      congr 1
      field_simp
    rw [hf0p]
    have hmul : p / 2 * x⁻¹ = p / (2 * x) := by
      field_simp
    have hp2 : 0 < p / 2 := by linarith
    calc
      x⁻¹ = (p / 2)⁻¹ * (p / 2 * x⁻¹) := by field_simp
      _ = (p / 2)⁻¹ * (p / (2 * x)) := by rw [hmul]
      _ ≤ (p / 2)⁻¹ * Real.exp (p / (2 * x)) :=
        mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hp2.le)
  have hint : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hinv_Ioc
  rw [intervalIntegrable_inv_iff] at hint
  rcases hint with h01 | h0
  · norm_num at h01
  · exact h0 ⟨by norm_num, by norm_num⟩

theorem disproof : ¬ (type_of% @OMA.S_mo_419577.main) := by
  intro hmain
  rcases hmain weightedSpace weightedNorm weightedSpace_isQBFS with ⟨p, hp, hsub⟩
  exact f0_not_memLp hp (hsub f0 f0_mem)

end OMA.P_mo_419577

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419577.main) :=
  OMA.P_mo_419577.disproof
