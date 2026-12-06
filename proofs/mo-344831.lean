import OMAStatements.S_mo_344831

open OMA.S_mo_344831
open MeasureTheory

namespace OMA.Mo344831

lemma tanh_square (x : ℝ) :
    Real.tanh x ^ 2 + 1 / Real.cosh x ^ 2 = 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  field_simp
  nlinarith [Real.cosh_sq_sub_sinh_sq x]

lemma tanh_derivative (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x)
    (Real.cosh_pos x).ne'
  rw [← pow_two (Real.cosh x), ← pow_two (Real.sinh x),
    Real.cosh_sq_sub_sinh_sq] at h
  have ht : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
  have hc : 1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := by
    linarith [tanh_square x]
  rw [hc, ht]
  exact h

lemma energy_identity (L : ℝ) (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) :
    bulk L u = defect L u + alpha L * ends L u := by
  let t : ℝ → ℝ := fun x => Real.tanh (x - L / 2)
  let d : ℝ → ℝ := fun x =>
    (1 - t x ^ 2) * u x ^ 2 + t x * (2 * u x * deriv u x)
  have htD (x : ℝ) : HasDerivAt t (1 - t x ^ 2) x := by
    simpa [t, Function.comp_def] using (tanh_derivative (x - L / 2)).comp x
      ((hasDerivAt_id x).sub_const (L / 2))
  have huD (x : ℝ) : HasDerivAt u (deriv u x) x :=
    (hu.differentiable (by norm_num) x).hasDerivAt
  have ht : Continuous t := continuous_iff_continuousAt.mpr fun x =>
    (htD x).continuousAt
  have hv : Continuous (deriv u) := hu.continuous_deriv (by norm_num)
  have hd : Continuous d := by
    exact (continuous_const.sub (ht.pow 2)).mul (hu.continuous.pow 2) |>.add
      (ht.mul ((continuous_const.mul hu.continuous).mul hv))
  have hs : Continuous (fun x => (deriv u x - t x * u x) ^ 2) :=
    (hv.sub (ht.mul hu.continuous)).pow 2
  have hFTC : (∫ x in (0 : ℝ)..L, d x) = t L * u L ^ 2 - t 0 * u 0 ^ 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx
      simpa only [d, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
        (htD x).fun_mul ((huD x).fun_pow 2)
    · exact hd.intervalIntegrable _ _
  have htL : t L = alpha L := by
    change Real.tanh (L - L / 2) = Real.tanh (L / 2)
    rw [show L - L / 2 = L / 2 by ring]
  have ht0 : t 0 = -alpha L := by
    simp [t, alpha, Real.tanh_neg]
  have heq : (fun x => (deriv u x) ^ 2 + u x ^ 2) =
      fun x => (deriv u x - t x * u x) ^ 2 + d x := by
    funext x
    dsimp [d]
    ring
  unfold bulk
  rw [heq, intervalIntegral.integral_add (hs.intervalIntegrable _ _)
    (hd.intervalIntegrable _ _), hFTC, htL, ht0]
  change defect L u + (alpha L * u L ^ 2 - -alpha L * u 0 ^ 2) =
    defect L u + alpha L * ends L u
  unfold ends
  ring

lemma extremal_smooth (L : ℝ) : ContDiff ℝ 1 (extremal L) := by
  unfold extremal
  fun_prop

lemma extremal_defect (L : ℝ) : defect L (extremal L) = 0 := by
  have h (x : ℝ) : deriv (extremal L) x = Real.sinh (x - L / 2) := by
    have hc : HasDerivAt (fun y : ℝ => Real.cosh (y - L / 2))
        (Real.sinh (x - L / 2)) x := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (Real.hasDerivAt_cosh (x - L / 2)).comp x
          ((hasDerivAt_id x).sub_const (L / 2))
    exact hc.deriv
  have heq : (fun x => (deriv (extremal L) x -
      Real.tanh (x - L / 2) * extremal L x) ^ 2) = fun _ => (0 : ℝ) := by
    funext x
    rw [h, Real.tanh_eq_sinh_div_cosh]
    simp [extremal, (Real.cosh_pos (x - L / 2)).ne']
  unfold defect
  rw [heq, intervalIntegral.integral_zero]

end OMA.Mo344831

theorem OMA.solution : type_of% @OMA.S_mo_344831.main := by
  intro L hL
  have ha : 0 < alpha L := by
    unfold alpha
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  have hmul : (alpha L)⁻¹ * alpha L = 1 := inv_mul_cancel₀ ha.ne'
  constructor
  · intro u hu
    have hd : 0 ≤ defect L u := by
      exact intervalIntegral.integral_nonneg hL.le (fun x hx => sq_nonneg _)
    have htrace : alpha L * ends L u ≤ bulk L u := by
      linarith [OMA.Mo344831.energy_identity L u hu]
    have htrace' := mul_le_mul_of_nonneg_left htrace (inv_nonneg.mpr ha.le)
    rw [← mul_assoc, hmul, one_mul] at htrace'
    linarith
  · intro K hK
    have hK' := hK (extremal L) (OMA.Mo344831.extremal_smooth L)
    have he : bulk L (extremal L) = alpha L * ends L (extremal L) := by
      rw [OMA.Mo344831.energy_identity L _ (OMA.Mo344831.extremal_smooth L),
        OMA.Mo344831.extremal_defect, zero_add]
    have hb : 0 < bulk L (extremal L) := by
      rw [he]
      apply mul_pos ha
      unfold ends extremal
      exact add_pos_of_pos_of_nonneg (pow_pos (Real.cosh_pos _) _) (sq_nonneg _)
    have htrace : (alpha L)⁻¹ * bulk L (extremal L) = ends L (extremal L) := by
      rw [he, ← mul_assoc, hmul, one_mul]
    apply le_of_mul_le_mul_right _ hb
    rw [add_mul, one_mul, htrace]
    exact hK'
