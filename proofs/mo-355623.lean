import OMAStatements.S_mo_355623
import Mathlib


open OMA.S_mo_355623

theorem OMA.solution : type_of% @OMA.S_mo_355623.main := by
  intro f p k hp hf
  have hnorm_real : ∀ r : ℝ, ‖(r : ℂ)‖ = |r| := by
    intro r
    have h : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal]
      ring
    calc
      ‖(r : ℂ)‖ = Real.sqrt (‖(r : ℂ)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (r ^ 2) := by rw [h]
      _ = |r| := Real.sqrt_sq_eq_abs r
  have hω : omega f p - star (omega f p) = Complex.I * (Real.sqrt p : ℂ) := by
    simp [omega]
    ring
  have hdetNum : detNum f p k = (f : ℂ)^3 * (omega f p - star (omega f p)) := by
    simp [detNum, Matrix.det_fin_two]
    ring
  have hdetDen : detDen f p = (f : ℂ) * (omega f p - star (omega f p)) := by
    simp [detDen, Matrix.det_fin_two]
    ring
  rw [hdetNum, hdetDen, hω]
  have hnorm_num : ‖(f : ℂ)^3 * (Complex.I * (Real.sqrt p : ℂ))‖ = |f|^3 * Real.sqrt p := by
    rw [norm_mul, norm_pow, hnorm_real f, norm_mul, Complex.norm_I, one_mul,
      hnorm_real (Real.sqrt p), abs_of_nonneg (Real.sqrt_nonneg p)]
  have hnorm_den : ‖(f : ℂ) * (Complex.I * (Real.sqrt p : ℂ))‖ = |f| * Real.sqrt p := by
    rw [norm_mul, hnorm_real f, norm_mul, Complex.norm_I, one_mul,
      hnorm_real (Real.sqrt p), abs_of_nonneg (Real.sqrt_nonneg p)]
  rw [hnorm_num, hnorm_den]
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hsne : Real.sqrt p ≠ 0 := ne_of_gt hs
  have habsf : |f| ≠ 0 := abs_ne_zero.mpr hf
  have hprod : |f| * Real.sqrt p ≠ 0 := mul_ne_zero habsf hsne
  have hratio : (|f|^3 * Real.sqrt p) / (|f| * Real.sqrt p) = |f|^2 := by
    rw [div_eq_iff hprod]
    ring
  rw [hratio]
  have hsq : |f|^2 = f^2 := by rw [sq_abs]
  rw [hsq]
  have hf2 : f ^ 2 ≠ 0 := pow_ne_zero 2 hf
  simpa [one_div] using inv_mul_cancel₀ hf2
