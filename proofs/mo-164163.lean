import OMAStatements.S_mo_164163
import Mathlib

/-!
`Q` is invertible, so `A * D = D * A = 1`. Blockwise, `D *ᵥ w = solveBlock Q w`, hence
`xᵀ D x` is the sum over the blocks of the positive semidefinite forms of `Q⁻¹`, positive on a
block where `x` is nonzero: `D` is positive definite and so is `S = (Bᵀ)ᵀ D Bᵀ` since `Bᵀ` is
injective. The factorisation follows by multiplying the block matrices.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_164163.main := by
  intro n k m Q B hQ hB A D S
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hQi : Q⁻¹.PosDef := hQ.inv
  have hAD : A * D = 1 := by
    show blockDiagonal (fun _ : Fin k => Q) * blockDiagonal (fun _ : Fin k => Q⁻¹) = 1
    rw [← Matrix.blockDiagonal_mul]
    simp only [Matrix.mul_nonsing_inv Q hdet]
    exact Matrix.blockDiagonal_one (o := Fin k) (m := Fin n) (α := ℝ)
  have hDA : D * A = 1 := by
    show blockDiagonal (fun _ : Fin k => Q⁻¹) * blockDiagonal (fun _ : Fin k => Q) = 1
    rw [← Matrix.blockDiagonal_mul]
    simp only [Matrix.nonsing_inv_mul Q hdet]
    exact Matrix.blockDiagonal_one (o := Fin k) (m := Fin n) (α := ℝ)
  have hDv : ∀ w : Fin n × Fin k → ℝ, D *ᵥ w = OMA.S_mo_164163.solveBlock Q w := by
    intro w
    funext p
    obtain ⟨i, a⟩ := p
    simp [D, Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type,
      OMA.S_mo_164163.solveBlock]
  have hD : D.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_blockDiagonal_iff.mpr fun _ => hQi.isHermitian, fun x hx => ?_⟩
    rw [star_trivial, hDv]
    have e : x ⬝ᵥ OMA.S_mo_164163.solveBlock Q x =
        ∑ a, (fun j => x (j, a)) ⬝ᵥ (Q⁻¹ *ᵥ fun j => x (j, a)) := by
      simp only [dotProduct, OMA.S_mo_164163.solveBlock, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [e]
    obtain ⟨⟨i, a⟩, hia⟩ := Function.ne_iff.mp hx
    have hxa : (fun j => x (j, a)) ≠ 0 := fun h => hia (congrFun h i)
    refine Finset.sum_pos' (fun b _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩
    · have := hQi.posSemidef.dotProduct_mulVec_nonneg (fun j => x (j, b))
      rwa [star_trivial] at this
    · have := hQi.dotProduct_mulVec_pos hxa
      rwa [star_trivial] at this
  have hSpd : S.PosDef := by
    have h := hD.conjTranspose_mul_mul_same hB
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at h
  refine ⟨hSpd, fun v => ?_, ?_⟩
  · show (B * D * Bᵀ) *ᵥ v = _
    rw [← hDv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  · have hAD' : ∀ X : Matrix (Fin n × Fin k) (Fin m) ℝ, A * (D * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hAD, Matrix.one_mul]
    have hS : S = B * (D * Bᵀ) := Matrix.mul_assoc B D Bᵀ
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, Matrix.mul_assoc, hAD', hDA, hS, add_neg_cancel]
