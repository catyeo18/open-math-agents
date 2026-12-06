import OMAStatements.S_mo_237552

/-! The real Gaussian series is the complex theta function on the imaginary axis. -/

open OMA.S_mo_237552 Complex

namespace OMA.Am59c

lemma theta_term (t k : ℝ) :
    (Real.exp (-Real.pi * k ^ 2 * t) : ℂ) =
      Complex.exp (Real.pi * I * (k : ℂ) ^ 2 * (I * (t : ℂ))) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination (-(Real.pi : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)) * I_mul_I

lemma theta_eq (t : ℝ) : (Theta t : ℂ) = jacobiTheta (I * (t : ℂ)) := by
  unfold Theta jacobiTheta
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun k => by simpa using theta_term t (k : ℝ)

end OMA.Am59c

open OMA.Am59c in
theorem OMA.solution : type_of% @OMA.S_mo_237552.main := by
  intro t ht
  have hτ : 0 < (I * (t : ℂ)).im := by simpa using ht
  refine ⟨?_, ?_⟩
  · let τ : UpperHalfPlane := ⟨I * (t : ℂ), hτ⟩
    have h1 := jacobiTheta_S_smul τ
    have h2 : ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) = I * ((1 / t : ℝ) : ℂ) := by
      rw [UpperHalfPlane.modular_S_smul]
      simp only [τ]
      have hI : (I : ℂ) ≠ 0 := I_ne_zero
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      push_cast
      field_simp
      linear_combination (-1 : ℂ) * I_mul_I
    have h3 : (-I * (τ : ℂ)) = (t : ℂ) := by
      simp only [τ]
      linear_combination (-(t : ℂ)) * I_mul_I
    rw [h2, h3] at h1
    have h4 : (t : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt t : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.le]
      push_cast
      rfl
    rw [h4, ← theta_eq (1 / t), ← theta_eq t] at h1
    exact_mod_cast h1
  · have h := hasSum_nat_jacobiTheta hτ
    rw [← theta_eq] at h
    have h2 : HasSum (fun n : ℕ => ((Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t) : ℝ) : ℂ))
        (((Theta t - 1) / 2 : ℝ) : ℂ) := by
      convert h using 1
      · funext n
        simpa using theta_term t ((n : ℝ) + 1)
      · push_cast; ring
    exact (Complex.hasSum_ofReal.1 h2).tsum_eq
