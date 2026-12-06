import OMAStatements.S_mo_248187

open OMA.S_mo_248187
open MeasureTheory Filter Set
open scoped Topology Interval

private lemma mo_pos (x : ℝ) : 0 < 1+x^2 := by positivity

private lemma mo_phase_pos (x : ℝ) : 0 < phase x :=
  Real.sqrt_pos.2 (mo_pos x)

private lemma mo_phase_sq (x : ℝ) : phase x ^ 2 = 1+x^2 :=
  Real.sq_sqrt (mo_pos x).le

private lemma mo_amp_pos (x : ℝ) : 0 < amp x :=
  Real.rpow_pos_of_pos (mo_pos x) _

private lemma mo_amp_le (x : ℝ) : amp x ≤ 1 := by
  unfold amp
  calc
    _ ≤ (1+x^2) ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num)
    _ = _ := Real.rpow_zero _

private lemma mo_amp_cont : Continuous amp := by
  unfold amp
  exact (continuous_const.add (continuous_id.pow 2)).rpow_const
    (fun x => Or.inl (mo_pos x).ne')

private lemma mo_phase_cont : Continuous phase := by
  unfold phase
  exact Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))

private lemma mo_amp_int : Integrable amp := by
  have hp : IntegrableOn amp (Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -(3:ℝ)/2) (c := 1)
      (by norm_num) (by norm_num)).mono' mo_amp_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_eq_abs, abs_of_pos (mo_amp_pos x)]
    unfold amp
    calc
      _ ≤ (x ^ (2 : ℕ)) ^ (-(3:ℝ)/4) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx'.le]
        norm_num
  have hn := hp.comp_neg
  have he : (fun x : ℝ => amp (-x)) = amp := by
    funext x
    simp [amp]
  rw [he] at hn
  have hm : IntegrableOn amp (Icc (-1 : ℝ) 1) := mo_amp_cont.integrableOn_Icc
  have h := (hn.union hm).union hp
  have hu : (-(Ioi (1 : ℝ)) ∪ Icc (-1 : ℝ) 1) ∪ Ioi (1 : ℝ) = univ := by
    ext x
    simp only [mem_union, mem_Icc, mem_Ioi, mem_univ, iff_true]
    by_cases h₁ : x < -1
    · exact Or.inl (Or.inl (by simpa using h₁))
    · by_cases h₂ : x ≤ 1
      · exact Or.inl (Or.inr ⟨le_of_not_gt h₁, h₂⟩)
      · exact Or.inr (lt_of_not_ge h₂)
  simpa [hu] using h

private lemma mo_amp_sq (x : ℝ) : amp x ^ 2 = 1 / phase x ^ 3 := by
  rw [← Real.rpow_natCast (amp x) 2, ← Real.rpow_natCast (phase x) 3]
  unfold amp phase
  rw [← Real.rpow_mul (mo_pos x).le, Real.sqrt_eq_rpow, ← Real.rpow_mul (mo_pos x).le]
  have h : -(3:ℝ) / 4 * (2:ℕ) = -(1 / 2 * (3:ℕ)) := by norm_num
  rw [h, Real.rpow_neg (mo_pos x).le]
  exact (one_div _).symm

private lemma mo_vel_deriv (x : ℝ) : HasDerivAt vel (amp x ^ 2) x := by
  have hs : HasDerivAt phase (x / phase x) x := by
    have h := (Real.hasDerivAt_sqrt (mo_pos x).ne').comp x
      (((hasDerivAt_id x).pow 2).const_add 1)
    have he : 1 / (2 * phase x) * ((2:ℕ) * x ^ (2-1) * 1) = x / phase x := by
      norm_num
      ring
    exact he ▸ h
  have hd := (hasDerivAt_id x).div hs (mo_phase_pos x).ne'
  have he : (1 * phase x - x * (x / phase x)) / phase x ^ 2 = amp x ^ 2 := by
    rw [mo_amp_sq]
    field_simp [(mo_phase_pos x).ne']
    nlinarith [mo_phase_sq x]
  exact he ▸ hd

private lemma mo_vel_top : Tendsto vel atTop (𝓝 1) := by
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hc : ContinuousAt (fun y : ℝ => 1 / phase y) 0 :=
    continuousAt_const.div mo_phase_cont.continuousAt (mo_phase_pos 0).ne'
  have hl := hc.tendsto.comp hi
  have hz : 1 / phase 0 = 1 := by norm_num [phase]
  rw [hz] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change 1 / phase x⁻¹ = x / phase x
  have hh : 1 + x ^ 2 = x ^ 2 * (1 + (x⁻¹)^2) := by
    field_simp [hx.ne']
    ring
  have hp : phase x = x * phase x⁻¹ := by
    unfold phase
    rw [hh, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos hx]
  rw [hp]
  field_simp [hx.ne', (mo_phase_pos _).ne']

private lemma mo_vel_bot : Tendsto vel atBot (𝓝 (-1)) := by
  apply ((mo_vel_top.comp
    (tendsto_neg_atBot_atTop : Tendsto (fun x : ℝ => -x) atBot atTop)).neg).congr'
  exact Eventually.of_forall (fun x => by simp [vel, phase, neg_div])

private lemma mo_shift (a x : ℝ) :
    Tendsto (fun t : ℝ => x+a/t) atTop (𝓝 x) := by
  have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  simpa only [div_eq_mul_inv, mul_zero, add_zero] using
    (tendsto_const_nhds (x := x)).add (hi.const_mul a)

private lemma mo_arg (a x : ℝ) :
    Tendsto (fun t : ℝ => t * (phase (x+a/t) - phase x)) atTop (𝓝 (a * vel x)) := by
  have h := mo_shift a x
  have hp := mo_phase_cont.continuousAt.tendsto.comp h
  have hn := (tendsto_const_nhds (x := a)).mul ((tendsto_const_nhds (x := x)).add h)
  have hd := hp.add (tendsto_const_nhds (x := phase x))
  have hl := hn.div hd (show phase x + phase x ≠ 0 from (add_pos (mo_phase_pos x) (mo_phase_pos x)).ne')
  have hv : a * (x+x) / (phase x + phase x) = a * vel x := by
    unfold vel
    field_simp [(mo_phase_pos x).ne']
  rw [hv] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change a * (x + (x+a/t)) / (phase (x+a/t) + phase x) =
    t * (phase (x+a/t) - phase x)
  apply (div_eq_iff (add_pos (mo_phase_pos _) (mo_phase_pos _)).ne').2
  calc
    _ = t * ((x+a/t)^2 - x^2) := by
      field_simp [ht.ne']
      ring
    _ = t * (phase (x+a/t)^2 - phase x^2) := by rw [mo_phase_sq, mo_phase_sq]; ring
    _ = _ := by ring

private lemma mo_pointwise (a x : ℝ) :
    Tendsto (fun t : ℝ => osc t a x) atTop (𝓝 (model a x)) := by
  have h₁ := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((mo_amp_cont.continuousAt.tendsto.comp (mo_shift a x)).const_mul (amp x))
  have h₂ := Complex.continuous_ofReal.continuousAt.tendsto.comp (mo_arg a x)
  have h₃ := Complex.continuous_exp.continuousAt.tendsto.comp (h₂.const_mul Complex.I)
  simpa [Function.comp_def, osc, model, pow_two] using h₁.mul h₃

private lemma mo_norm_osc (t a x : ℝ) : ‖osc t a x‖ ≤ amp x := by
  unfold osc
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (mo_amp_pos _) (mo_amp_pos _))]
  exact mul_le_of_le_one_right (mo_amp_pos _).le (mo_amp_le _)

private lemma mo_osc_cont (t a : ℝ) : Continuous (osc t a) := by
  unfold osc
  exact (Complex.continuous_ofReal.comp
    (mo_amp_cont.mul (mo_amp_cont.comp (continuous_id.add continuous_const)))).mul
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul
        ((mo_phase_cont.comp (continuous_id.add continuous_const)).sub mo_phase_cont)))))

private lemma mo_model_int (a : ℝ) : Integrable (model a) := by
  have hv : Continuous vel := continuous_iff_continuousAt.2 (fun x => (mo_vel_deriv x).continuousAt)
  have hc : Continuous (model a) := by
    unfold model
    exact (Complex.continuous_ofReal.comp (mo_amp_cont.pow 2)).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul hv))))
  refine mo_amp_int.mono' hc.aestronglyMeasurable (Eventually.of_forall (fun x => ?_))
  unfold model
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_of_le_one_right (mo_amp_pos _).le (mo_amp_le _)

private lemma mo_eval (a : ℝ) :
    (∫ x : ℝ, model a x) = ((2 * Real.sinc a : ℝ) : ℂ) := by
  by_cases ha : a = 0
  · subst a
    have hd (x : ℝ) : HasDerivAt (fun y : ℝ => (vel y : ℂ)) (model 0 x) x := by
      simpa [model] using (mo_vel_deriv x).ofReal_comp
    have hb := Complex.continuous_ofReal.continuousAt.tendsto.comp mo_vel_bot
    have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp mo_vel_top
    rw [integral_of_hasDerivAt_of_tendsto hd (mo_model_int 0) hb ht]
    norm_num
  · let c : ℂ := Complex.I * (a : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha)
    let g : ℝ → ℂ := fun y => Complex.exp (Complex.I * (↑(a*y) : ℂ)) / c
    have hg : Continuous g := by
      dsimp [g]
      exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).div_const c
    have hd (x : ℝ) : HasDerivAt (g ∘ vel) (model a x) x := by
      have h := ((((mo_vel_deriv x).const_mul a).ofReal_comp.const_mul Complex.I).cexp).div_const c
      have he : Complex.exp (Complex.I * (↑(a * vel x) : ℂ)) *
          (Complex.I * (↑(a * amp x ^ 2) : ℂ)) / c = model a x := by
        unfold model
        push_cast
        have hc' : Complex.I * (a : ℂ) = c := rfl
        calc
          _ = ((amp x : ℂ) ^ 2 * Complex.exp (Complex.I * ((a : ℂ) * (vel x : ℂ)))) *
              c / c := by rw [← hc']; ring
          _ = _ := mul_div_cancel_right₀ _ hc
      exact he ▸ h
    rw [integral_of_hasDerivAt_of_tendsto hd (mo_model_int a)
      (hg.continuousAt.tendsto.comp mo_vel_bot) (hg.continuousAt.tendsto.comp mo_vel_top)]
    dsimp [g]
    rw [mul_one, mul_neg_one, Complex.ofReal_neg, ← sub_div,
      mul_comm Complex.I (a : ℂ), mul_comm Complex.I (-(a : ℂ)), Complex.exp_mul_I,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Real.sinc_of_ne_zero ha]
    dsimp [c]
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sin]
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr ha]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_248187.main := by
  intro a
  rw [← mo_eval a]
  apply tendsto_integral_filter_of_dominated_convergence amp
  · exact Eventually.of_forall (fun t => (mo_osc_cont t a).aestronglyMeasurable)
  · exact Eventually.of_forall (fun t => Eventually.of_forall (mo_norm_osc t a))
  · exact mo_amp_int
  · exact Eventually.of_forall (mo_pointwise a)
