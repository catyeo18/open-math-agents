import OMAStatements.S_mo_330412
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_330412.main := by
  intro n hn hn2
  rintro ⟨A, hA⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  have hi10 : i1 ≠ i0 := Ne.symm hi01
  let e : Fin n → ℝ := fun i => if i = i0 then 1 else 0
  let c : ℝ → Fin n → ℝ := fun t i =>
    (if i = i0 then 1 - 2 * t else 0) +
      if i = i1 then 4 * t * (1 - t) else 0
  have hc0 : c 0 = e := by
    funext i
    by_cases h : i = i0 <;> norm_num [c, e, h]
  have hc1 : c 1 = -e := by
    funext i
    by_cases h : i = i0 <;> norm_num [c, e, h]
  have hcne (t : ℝ) : c t ≠ 0 := by
    intro h
    have ht : 1 - 2 * t = 0 := by
      simpa [c, hi01] using congrFun h i0
    have hu : 4 * t * (1 - t) = 0 := by
      simpa [c, hi10] using congrFun h i1
    have htval : t = (1 / 2 : ℝ) := by linarith
    rw [htval] at hu
    norm_num at hu
  have hdet_ne : ∀ {x : Fin n → ℝ}, x ≠ 0 → Matrix.det (A x) ≠ 0 := by
    intro x hx hd
    have hs : (∑ i, x i ^ 2) ^ n = 0 := by
      rw [← hA x, hd]
      simp
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      apply hx
      funext i
      exact h i
    have hspos : 0 < ∑ i, x i ^ 2 := by
      refine Finset.sum_pos' (fun j _ => sq_nonneg (x j)) ?_
      exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    have hp : 0 < (∑ i, x i ^ 2) ^ n := pow_pos hspos n
    rw [hs] at hp
    exact lt_irrefl 0 hp
  let f : ℝ → ℝ := fun t => Matrix.det (A (c t))
  let d : ℝ := Matrix.det (A e)
  have hf0 : f 0 = d := by
    change Matrix.det (A (c 0)) = d
    rw [hc0]
  have hneg : (-1 : ℝ) ^ n = -1 := hn.neg_one_pow
  have hf1 : f 1 = -d := by
    change Matrix.det (A (c 1)) = -d
    rw [hc1, map_neg, Matrix.det_neg]
    simp [d, hneg]
  have hccont : Continuous c := by
    refine continuous_pi fun i => ?_
    simp only [c]
    split_ifs <;> fun_prop
  have hAcont : Continuous A := A.continuous_of_finiteDimensional
  have hcont : Continuous f := by
    change Continuous (fun t : ℝ => Matrix.det (A (c t)))
    have hAc : Continuous (fun t : ℝ => A (c t)) := hAcont.comp hccont
    simp only [Matrix.det_apply]
    refine continuous_finset_sum _ fun σ _ => continuous_const.smul ?_
    refine continuous_finset_prod _ fun j _ => ?_
    exact (continuous_apply j).comp ((continuous_apply (σ j)).comp hAc)
  have hmem : (0 : ℝ) ∈ Set.uIcc (f 0) (f 1) := by
    rw [hf0, hf1, Set.mem_uIcc]
    rcases le_total 0 d with hd | hd
    · exact Or.inr ⟨neg_nonpos.mpr hd, hd⟩
    · exact Or.inl ⟨hd, neg_nonneg.mpr hd⟩
  obtain ⟨t, _, hft⟩ :=
    (intermediate_value_uIcc hcont.continuousOn) hmem
  apply hdet_ne (hcne t)
  simpa only [f] using hft
