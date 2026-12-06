import OMAReductions.R_mo_203178_R1

theorem OMA.solution : OMA.R_mo_203178_R1.H2 := by
  refine ⟨5, by norm_num, ?_⟩
  intro a ha x y
  let φ : ℝ → ℝ := fun t => (1 - t) * Real.exp (-a * t)
  let ψ : ℝ → ℝ := fun t => t * Real.exp (-a * (1 - t))
  let φ' : ℝ → ℝ := fun t => -(1 + a * (1 - t)) * Real.exp (-a * t)
  let ψ' : ℝ → ℝ := fun t => (1 + a * t) * Real.exp (-a * (1 - t))
  let u : ℝ → ℝ := fun t => x * φ t + y * ψ t
  have hφ_cd : ContDiff ℝ 1 φ :=
    (contDiff_const.sub contDiff_id).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hψ_cd : ContDiff ℝ 1 ψ :=
    contDiff_id.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  have hu_reg : OMA.S_mo_203178.regular u :=
    (contDiff_const.mul hφ_cd).add (contDiff_const.mul hψ_cd)
  have hu0 : u 0 = x := by simp [u, φ, ψ]
  have hu1 : u 1 = y := by simp [u, φ, ψ]
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hlin : HasDerivAt (fun s : ℝ => -a * s) (-a) t := by
      simpa using (hasDerivAt_id' t).const_mul (-a)
    exact (h1.mul hlin.exp).congr_deriv (by simp only [φ']; ring)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
    have h1mt : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hlin : HasDerivAt (fun s : ℝ => -a * (1 - s)) a t :=
      (h1mt.const_mul (-a)).congr_deriv (by ring)
    exact (h1.mul hlin.exp).congr_deriv (by simp only [ψ']; ring)
  have hu_deriv : ∀ t : ℝ, deriv u t = x * φ' t + y * ψ' t := by
    intro t
    exact (((hφ_deriv t).const_mul x).add ((hψ_deriv t).const_mul y)).deriv
  refine ⟨u, hu_reg, hu0, hu1, ?_⟩
  let g : ℝ → ℝ := fun t =>
    10 * a ^ 2 * x ^ 2 * Real.exp (-2 * a * t) +
      10 * a ^ 2 * y ^ 2 * Real.exp (-2 * a * (1 - t))
  have h_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (deriv u t) ^ 2 + (a * u t) ^ 2 ≤ g t := by
    intro t ht
    rcases ht with ⟨ht0, ht1⟩
    rw [hu_deriv t]
    have hexp1 : (Real.exp (-a * t)) ^ 2 = Real.exp (-2 * a * t) := by
      rw [sq, ← Real.exp_add]
      ring_nf
    have hexp2 : (Real.exp (-a * (1 - t))) ^ 2 = Real.exp (-2 * a * (1 - t)) := by
      rw [sq, ← Real.exp_add]
      ring_nf
    have hφ_b : (φ' t) ^ 2 + (a * φ t) ^ 2 ≤ 5 * a ^ 2 * Real.exp (-2 * a * t) := by
      have hsq : (1 + a * (1 - t)) ^ 2 + (a * (1 - t)) ^ 2 ≤ 5 * a ^ 2 := by
        have h_1mt_lo : 0 ≤ 1 - t := by linarith
        have h_1mt_hi : 1 - t ≤ 1 := by linarith
        have ha0 : 0 ≤ a := by linarith
        have h_a1mt_hi : a * (1 - t) ≤ a := mul_le_of_le_one_right ha0 h_1mt_hi
        have h_a1mt_lo : 0 ≤ a * (1 - t) := mul_nonneg ha0 h_1mt_lo
        nlinarith
      calc
        (φ' t) ^ 2 + (a * φ t) ^ 2
            = ((1 + a * (1 - t)) ^ 2 + (a * (1 - t)) ^ 2) * (Real.exp (-a * t)) ^ 2 := by
              simp only [φ', φ]
              ring
        _ ≤ (5 * a ^ 2) * (Real.exp (-a * t)) ^ 2 :=
              mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = 5 * a ^ 2 * Real.exp (-2 * a * t) := by rw [hexp1]
    have hψ_b : (ψ' t) ^ 2 + (a * ψ t) ^ 2 ≤ 5 * a ^ 2 * Real.exp (-2 * a * (1 - t)) := by
      have hsq : (1 + a * t) ^ 2 + (a * t) ^ 2 ≤ 5 * a ^ 2 := by
        have ha0 : 0 ≤ a := by linarith
        have h_at_hi : a * t ≤ a := mul_le_of_le_one_right ha0 ht1
        have h_at_lo : 0 ≤ a * t := mul_nonneg ha0 ht0
        nlinarith
      calc
        (ψ' t) ^ 2 + (a * ψ t) ^ 2
            = ((1 + a * t) ^ 2 + (a * t) ^ 2) * (Real.exp (-a * (1 - t))) ^ 2 := by
              simp only [ψ', ψ]
              ring
        _ ≤ (5 * a ^ 2) * (Real.exp (-a * (1 - t))) ^ 2 :=
              mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = 5 * a ^ 2 * Real.exp (-2 * a * (1 - t)) := by rw [hexp2]
    have hsplit1 : (x * φ' t + y * ψ' t) ^ 2 ≤ 2 * (x * φ' t) ^ 2 + 2 * (y * ψ' t) ^ 2 := by
      nlinarith [sq_nonneg (x * φ' t - y * ψ' t)]
    have hsplit2 : (a * u t) ^ 2 ≤ 2 * (a * (x * φ t)) ^ 2 + 2 * (a * (y * ψ t)) ^ 2 := by
      have hau : a * u t = a * (x * φ t) + a * (y * ψ t) := by
        simp only [u]
        ring
      rw [hau]
      nlinarith [sq_nonneg (a * (x * φ t) - a * (y * ψ t))]
    have hcomb : (x * φ' t + y * ψ' t) ^ 2 + (a * u t) ^ 2 ≤
        2 * x ^ 2 * ((φ' t) ^ 2 + (a * φ t) ^ 2) +
          2 * y ^ 2 * ((ψ' t) ^ 2 + (a * ψ t) ^ 2) := by
      linarith [hsplit1, hsplit2, show 2 * (x * φ' t) ^ 2 + 2 * (a * (x * φ t)) ^ 2 =
        2 * x ^ 2 * ((φ' t) ^ 2 + (a * φ t) ^ 2) by ring,
        show 2 * (y * ψ' t) ^ 2 + 2 * (a * (y * ψ t)) ^ 2 =
        2 * y ^ 2 * ((ψ' t) ^ 2 + (a * ψ t) ^ 2) by ring]
    have hm1 : 2 * x ^ 2 * ((φ' t) ^ 2 + (a * φ t) ^ 2) ≤
        10 * a ^ 2 * x ^ 2 * Real.exp (-2 * a * t) := by
      have hx2 : 0 ≤ 2 * x ^ 2 := by positivity
      calc
        2 * x ^ 2 * ((φ' t) ^ 2 + (a * φ t) ^ 2)
            ≤ 2 * x ^ 2 * (5 * a ^ 2 * Real.exp (-2 * a * t)) :=
              mul_le_mul_of_nonneg_left hφ_b hx2
        _ = 10 * a ^ 2 * x ^ 2 * Real.exp (-2 * a * t) := by ring
    have hm2 : 2 * y ^ 2 * ((ψ' t) ^ 2 + (a * ψ t) ^ 2) ≤
        10 * a ^ 2 * y ^ 2 * Real.exp (-2 * a * (1 - t)) := by
      have hy2 : 0 ≤ 2 * y ^ 2 := by positivity
      calc
        2 * y ^ 2 * ((ψ' t) ^ 2 + (a * ψ t) ^ 2)
            ≤ 2 * y ^ 2 * (5 * a ^ 2 * Real.exp (-2 * a * (1 - t))) :=
              mul_le_mul_of_nonneg_left hψ_b hy2
        _ = 10 * a ^ 2 * y ^ 2 * Real.exp (-2 * a * (1 - t)) := by ring
    exact hcomb.trans (add_le_add hm1 hm2)
  have hint_lhs : IntervalIntegrable (fun t => (deriv u t) ^ 2 + (a * u t) ^ 2) MeasureTheory.volume 0 1 := by
    have heq : (fun t => (deriv u t) ^ 2 + (a * u t) ^ 2) =
        (fun t => (x * φ' t + y * ψ' t) ^ 2 + (a * u t) ^ 2) := by
      funext t
      rw [hu_deriv t]
    rw [heq]
    refine Continuous.intervalIntegrable ?_ 0 1
    fun_prop
  have hint_rhs : IntervalIntegrable g MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    fun_prop
  have hmono : OMA.S_mo_203178.bulk a u ≤ ∫ t in (0 : ℝ)..1, g t := by
    rw [OMA.S_mo_203178.bulk]
    exact intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs h_pt
  let F : ℝ → ℝ := fun t =>
    -(5 * a * x ^ 2) * Real.exp (-2 * a * t) + (5 * a * y ^ 2) * Real.exp (-2 * a * (1 - t))
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (g t) t := by
    intro t _
    have h1mt : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hlin1 : HasDerivAt (fun s : ℝ => -2 * a * s) (-2 * a) t := by
      simpa using (hasDerivAt_id' t).const_mul (-2 * a)
    have h1 : HasDerivAt (fun s : ℝ => -(5 * a * x ^ 2) * Real.exp (-2 * a * s))
        (10 * a ^ 2 * x ^ 2 * Real.exp (-2 * a * t)) t :=
      (hlin1.exp.const_mul (-(5 * a * x ^ 2))).congr_deriv (by ring)
    have hlin2 : HasDerivAt (fun s : ℝ => -2 * a * (1 - s)) (2 * a) t :=
      (h1mt.const_mul (-2 * a)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => (5 * a * y ^ 2) * Real.exp (-2 * a * (1 - s)))
        (10 * a ^ 2 * y ^ 2 * Real.exp (-2 * a * (1 - t))) t :=
      (hlin2.exp.const_mul (5 * a * y ^ 2)).congr_deriv (by ring)
    exact h1.add h2
  have hint_g : ∫ t in (0 : ℝ)..1, g t = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_rhs
  have hF_eval : F 1 - F 0 ≤ 5 * OMA.S_mo_203178.ends a x y := by
    have hexp_pos : 0 < Real.exp (-2 * a) := Real.exp_pos (-2 * a)
    have hcoeff : 0 ≤ 5 * a * (x ^ 2 + y ^ 2) := by positivity
    have hdiff : F 1 - F 0 = 5 * a * (x ^ 2 + y ^ 2) * (1 - Real.exp (-2 * a)) := by
      simp only [F, sub_self, mul_zero, Real.exp_zero, sub_zero, mul_one]
      ring
    rw [hdiff, OMA.S_mo_203178.ends]
    nlinarith
  exact hmono.trans (hint_g ▸ hF_eval)
