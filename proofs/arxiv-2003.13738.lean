import OMAStatements.S_arxiv_2003_13738
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13738.main := by
  intro K ι _ _ _ M p c hp hc hM hE
  simp only [OMA.S_arxiv_2003_13738.eulerValue] at hE ⊢
  have hs : p⁻¹ / c ≠ 0 := div_ne_zero (inv_ne_zero hp) hc
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hphi : ((p⁻¹ / c) • (M⁻¹)ᵀ)⁻¹ = (p⁻¹ / c)⁻¹ • Mᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul,
      ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hMu, Matrix.transpose_one]
  have hsc : p⁻¹ • (p⁻¹ / c)⁻¹ • Mᵀ = c • Mᵀ := by
    rw [smul_smul]; congr 1; field_simp
  have htr : (1 - c • Mᵀ : Matrix ι ι K) = (1 - c • M)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
  show _ = ((1 - (p⁻¹ / c) • (M⁻¹)ᵀ)⁻¹ * (1 - p⁻¹ • ((p⁻¹ / c) • (M⁻¹)ᵀ)⁻¹)).det
  rw [hphi, hsc, htr, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_transpose,
    Ring.inverse_eq_inv', div_eq_mul_inv, mul_comm]
