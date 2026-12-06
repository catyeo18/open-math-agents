import OMAStatements.S_mo_416091
import Mathlib

/-!
Take n = E11, m = 10 E21 and k g = [[0,10],[10,g]], so that k g * n = m exactly.
Since k g is self-adjoint, every element of the generated algebra commutes with k g;
for k' = [[a,b],[c,d]] this forces b = c and 10 d = 10 a + g c. The trace-norm
condition gives |a| < 2 and |c| > 8, so |d| grows linearly in g, while |d| is bounded
by the operator norm of k' (compress by the diagonal projection E22).
-/

open scoped Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_416091.main := by
  refine ⟨!![0, 0; 10, 0], !![1, 0; 0, 0], fun g => !![0, 10; 10, (g : ℂ)],
    ⟨0, by norm_num, ?_⟩, ?_⟩
  · intro g
    have h0 : (!![0, 0; 10, 0] : Matrix (Fin 2) (Fin 2) ℂ) - !![0, 10; 10, (g : ℂ)] *
        !![1, 0; 0, 0] = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [OMA.S_mo_416091.traceNorm, h0]
    simp
  · rintro ⟨k', B, hk'⟩
    obtain ⟨hmem, hlt, hB⟩ := hk' ((2 * ⌈|B|⌉₊ + 10 : ℕ) : ℤ)
    generalize hNdef : (2 * ⌈|B|⌉₊ + 10 : ℕ) = N at hmem hlt hB
    generalize k' (N : ℤ) = M at hmem hlt hB
    have hmem' : M ∈ Set.centralizer (Set.centralizer ({!![0, 10; 10, ((N : ℤ) : ℂ)],
        star !![0, 10; 10, ((N : ℤ) : ℂ)]} : Set (Matrix (Fin 2) (Fin 2) ℂ))) := hmem
    have hstar : star (!![0, 10; 10, ((N : ℤ) : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) =
        !![0, 10; 10, ((N : ℤ) : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
    have hKc : (!![0, 10; 10, ((N : ℤ) : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Set.centralizer ({!![0, 10; 10, ((N : ℤ) : ℂ)],
          star !![0, 10; 10, ((N : ℤ) : ℂ)]} : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
      intro m hm
      rcases hm with rfl | hm
      · rfl
      · rw [Set.mem_singleton_iff] at hm
        rw [hm, hstar]
    have hcomm := hmem' _ hKc
    have e1 : 10 * M 1 0 = M 0 1 * 10 := by
      have h := congrFun (congrFun hcomm 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
    have e2 : 10 * M 1 1 = M 0 0 * 10 + M 0 1 * (N : ℂ) := by
      have h := congrFun (congrFun hcomm 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
    have hd : (N : ℂ) * M 1 0 = 10 * M 1 1 - 10 * M 0 0 := by
      linear_combination ((N : ℂ) / 10) * e1 - e2
    have hX : (!![0, 0; 10, 0] : Matrix (Fin 2) (Fin 2) ℂ) - M * !![1, 0; 0, 0] =
        !![-M 0 0, 0; 10 - M 1 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [OMA.S_mo_416091.traceNorm, hX, Real.sqrt_lt' one_pos] at hlt
    have hre : ((!![-M 0 0, 0; 10 - M 1 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
        star !![-M 0 0, 0; 10 - M 1 0, 0]).trace.re = ‖M 0 0‖ ^ 2 + ‖10 - M 1 0‖ ^ 2 := by
      rw [Matrix.trace_fin_two]
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
    rw [hre] at hlt
    have ha : ‖M 0 0‖ < 2 := by nlinarith [norm_nonneg (M 0 0), norm_nonneg (10 - M 1 0)]
    have hc0 : ‖10 - M 1 0‖ < 2 := by
      nlinarith [norm_nonneg (M 0 0), norm_nonneg (10 - M 1 0)]
    have hc : 8 < ‖M 1 0‖ := by
      have h := norm_sub_norm_le (10 : ℂ) (M 1 0)
      have h10 : ‖(10 : ℂ)‖ = 10 := by norm_num
      linarith
    have hentry : ‖M 1 1‖ ≤ ‖M‖ := by
      have hD : ‖(Matrix.diagonal (![0, 1] : Fin 2 → ℂ))‖ ≤ 1 := by
        rw [Matrix.l2_opNorm_diagonal]
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 ?_
        intro i
        fin_cases i <;> simp
      have hDMD : Matrix.diagonal (![0, 1] : Fin 2 → ℂ) * M * Matrix.diagonal ![0, 1] =
          Matrix.diagonal ![0, M 1 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      have e : ‖M 1 1‖ ≤ ‖(![0, M 1 1] : Fin 2 → ℂ)‖ :=
        norm_le_pi_norm (![0, M 1 1] : Fin 2 → ℂ) 1
      rw [← Matrix.l2_opNorm_diagonal (![0, M 1 1] : Fin 2 → ℂ), ← hDMD] at e
      calc ‖M 1 1‖ ≤ _ := e
        _ ≤ ‖Matrix.diagonal (![0, 1] : Fin 2 → ℂ) * M‖ *
            ‖(Matrix.diagonal (![0, 1] : Fin 2 → ℂ))‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖Matrix.diagonal (![0, 1] : Fin 2 → ℂ) * M‖ * 1 :=
            mul_le_mul_of_nonneg_left hD (norm_nonneg _)
        _ = ‖Matrix.diagonal (![0, 1] : Fin 2 → ℂ) * M‖ := mul_one _
        _ ≤ ‖(Matrix.diagonal (![0, 1] : Fin 2 → ℂ))‖ * ‖M‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * ‖M‖ := mul_le_mul_of_nonneg_right hD (norm_nonneg _)
        _ = ‖M‖ := one_mul _
    have h1 : (N : ℝ) * ‖M 1 0‖ ≤ 10 * ‖M 1 1‖ + 10 * ‖M 0 0‖ := by
      have h := norm_sub_le (10 * M 1 1) (10 * M 0 0)
      rw [← hd] at h
      simpa [norm_mul] using h
    have hN : (N : ℝ) = 2 * (⌈|B|⌉₊ : ℝ) + 10 := by
      rw [← hNdef]
      norm_num
    have hceil : |B| ≤ (⌈|B|⌉₊ : ℝ) := Nat.le_ceil _
    have hBabs : B ≤ |B| := le_abs_self B
    have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h8 : (N : ℝ) * 8 ≤ (N : ℝ) * ‖M 1 0‖ := mul_le_mul_of_nonneg_left hc.le hNpos
    have := abs_nonneg B
    linarith
