import OMAStatements.S_mo_488646

-- Problem: Attainment in rank-one least squares
-- Upstream: formal-conjectures statements/mo-488646.lean (declaration OMA.S_mo_488646.main)
-- Credit: @nithinlw

open Matrix

namespace Mo488646Proof

private def A : Matrix (Fin 3) (Fin 2 × Fin 2) ℝ :=
  fun i p =>
    if i = 0 then (if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0)
    else if i = 1 then (if p = (0, 1) then 1 else 0)
    else (if p = (1, 0) then 1 else 0)

private lemma A_mulVec_0 (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (A *ᵥ X.vec) 0 = X 0 0 - X 1 1 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, A, Matrix.vec]
  norm_num
  ring

private lemma A_mulVec_1 (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (A *ᵥ X.vec) 1 = X 1 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, A, Matrix.vec]
  norm_num

private lemma A_mulVec_2 (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (A *ᵥ X.vec) 2 = X 0 1 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, A, Matrix.vec]
  simp

private lemma A_rank : A.rank = 3 := by
  have hsurj : Function.Surjective A.mulVecLin := by
    intro v
    refine ⟨fun p =>
      if p = (0, 0) then v 0
      else if p = (0, 1) then v 1
      else if p = (1, 0) then v 2
      else 0, ?_⟩
    ext i
    rw [Matrix.mulVecLin_apply]
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, A]
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]

private def epsMat (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = 0 ∧ j = 0 then ε else 0

private lemma epsMat_rank {ε : ℝ} (hε : ε ≠ 0) : (epsMat ε).rank = 1 := by
  have hrange : LinearMap.range (epsMat ε).mulVecLin =
      Submodule.span ℝ {(fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)} := by
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨ε * w 0, ?_⟩
      ext i
      rw [Matrix.mulVecLin_apply]
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, epsMat]
    · rintro ⟨c, rfl⟩
      refine ⟨fun j => if j = 0 then c / ε else 0, ?_⟩
      ext i
      rw [Matrix.mulVecLin_apply]
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, epsMat, mul_div_cancel₀ c hε]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, epsMat]
  rw [Matrix.rank, hrange]
  have hne : (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) ≠ 0 := by
    intro h
    have := congr_fun h 0
    norm_num at this
  exact finrank_span_singleton hne

private lemma loss_epsMat (ε : ℝ) : OMA.S_mo_488646.loss A 0 (epsMat ε) = ε ^ 2 := by
  unfold OMA.S_mo_488646.loss
  rw [Fin.sum_univ_three, A_mulVec_0, A_mulVec_1, A_mulVec_2]
  simp [epsMat]

private lemma scalar_rank_ne_one (c : ℝ) : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank ≠ 1 := by
  by_cases hc : c = 0
  · subst hc
    simp [Matrix.rank_zero]
  · have hsurj : Function.Surjective (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin := by
      intro v
      refine ⟨fun i => c⁻¹ * v i, ?_⟩
      ext i
      rw [Matrix.mulVecLin_apply]
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_inv_cancel_left₀ hc]
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
    norm_num

end Mo488646Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488646.main) := by
  intro hmain
  obtain ⟨X, hXrank, hXmin⟩ :=
    hmain 2 3 (by norm_num) (by norm_num) Mo488646Proof.A Mo488646Proof.A_rank 0
  have hloss_nonneg : 0 ≤ OMA.S_mo_488646.loss Mo488646Proof.A 0 X := by
    unfold OMA.S_mo_488646.loss
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hloss_zero : OMA.S_mo_488646.loss Mo488646Proof.A 0 X = 0 := by
    by_contra hne
    have hpos : 0 < OMA.S_mo_488646.loss Mo488646Proof.A 0 X :=
      lt_of_le_of_ne hloss_nonneg (Ne.symm hne)
    set ε := Real.sqrt (OMA.S_mo_488646.loss Mo488646Proof.A 0 X / 2)
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (half_pos hpos)
    have hle := hXmin (Mo488646Proof.epsMat ε) (Mo488646Proof.epsMat_rank hε_pos.ne')
    rw [Mo488646Proof.loss_epsMat, Real.sq_sqrt (le_of_lt (half_pos hpos))] at hle
    linarith
  have hsum : (X 1 1 - X 0 0) ^ 2 + (X 1 0) ^ 2 + (X 0 1) ^ 2 = 0 := by
    have h0 := hloss_zero
    unfold OMA.S_mo_488646.loss at h0
    rw [Fin.sum_univ_three, Mo488646Proof.A_mulVec_0, Mo488646Proof.A_mulVec_1,
      Mo488646Proof.A_mulVec_2] at h0
    simpa using h0
  have h0 : X 1 1 - X 0 0 = 0 := by
    nlinarith [sq_nonneg (X 1 1 - X 0 0), sq_nonneg (X 1 0), sq_nonneg (X 0 1)]
  have h1 : X 1 0 = 0 := by
    nlinarith [sq_nonneg (X 1 1 - X 0 0), sq_nonneg (X 1 0), sq_nonneg (X 0 1)]
  have h2 : X 0 1 = 0 := by
    nlinarith [sq_nonneg (X 1 1 - X 0 0), sq_nonneg (X 1 0), sq_nonneg (X 0 1)]
  have hXeq : X = X 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  rw [hXeq] at hXrank
  exact Mo488646Proof.scalar_rank_ne_one (X 0 0) hXrank
