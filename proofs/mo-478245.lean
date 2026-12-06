import OMAStatements.S_mo_478245
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478245.main) := by
  intro h
  obtain ⟨C, hC⟩ := h 2 0
  let bnd : Matrix (Fin 2) (Fin 2) ℤ → ℤ := fun B => ∑ i, ∑ j, |B i j|
  have hb0 : ∀ B, 0 ≤ bnd B := fun B =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = (∑ B ∈ C, bnd B) + 1 := ⟨_, rfl⟩
  have hBle : ∀ B ∈ C, ∀ i j, |B i j| < M := by
    intro B hB i j
    have h1 : |B i j| ≤ ∑ j', |B i j'| :=
      Finset.single_le_sum (f := fun j' => |B i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j', |B i j'| ≤ bnd B :=
      Finset.single_le_sum (f := fun i' => ∑ j', |B i' j'|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)
    have h3 : bnd B ≤ ∑ B' ∈ C, bnd B' :=
      Finset.single_le_sum (f := bnd) (fun B' _ => hb0 B') hB
    linarith
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ B ∈ C, bnd B := Finset.sum_nonneg (fun B _ => hb0 B)
    linarith
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![2 * M, 0; 0, 0]
  have hA : A.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hev : ∀ i, Even (A i i) := by
    intro i; fin_cases i
    · exact ⟨M, by simp [A]; ring⟩
    · simp [A]
  have hdet : A.det = 0 := by simp [Matrix.det_fin_two, A]
  obtain ⟨B, hB, U, hU⟩ := hC A hA hev hdet
  set V : Matrix (Fin 2) (Fin 2) ℤ := ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ)
    with hVdef
  have hU1 : V * (U : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by rw [hVdef]; exact U.inv_mul
  have hU2 : (U : Matrix (Fin 2) (Fin 2) ℤ).transpose * V.transpose = 1 := by
    rw [← Matrix.transpose_mul, hU1, Matrix.transpose_one]
  have hBV : B = V * A * V.transpose := by
    calc B = (V * U) * B * ((U : Matrix (Fin 2) (Fin 2) ℤ).transpose * V.transpose) := by
          rw [hU1, hU2, Matrix.one_mul, Matrix.mul_one]
      _ = V * ((U : Matrix (Fin 2) (Fin 2) ℤ) * B * (U : Matrix (Fin 2) (Fin 2) ℤ).transpose) *
          V.transpose := by simp only [Matrix.mul_assoc]
      _ = V * A * V.transpose := by rw [← hU]
  have hentry : ∀ i, B i i = 2 * M * (V i 0) ^ 2 := by
    intro i; rw [hBV]; simp [Matrix.mul_apply, Fin.sum_univ_two, A]; ring
  have hdetV : IsUnit V.det := Matrix.isUnit_det_of_right_inverse hU1
  obtain ⟨i, hi⟩ : ∃ i, V i 0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Matrix.det_fin_two, hcon 0, hcon 1] at hdetV
    simp at hdetV
  have hsq : 1 ≤ (V i 0) ^ 2 := by
    have := sq_pos_of_ne_zero hi
    omega
  have := hBle B hB i i
  rw [hentry i] at this
  have hpos : 0 ≤ 2 * M * (V i 0) ^ 2 := by positivity
  rw [abs_of_nonneg hpos] at this
  nlinarith
