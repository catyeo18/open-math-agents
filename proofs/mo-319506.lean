import OMAStatements.S_mo_319506
import Mathlib

/-!
Given nodes `p` and weights `w`, test the rule on the smooth function `f x = ∏ i, (x - p i) ^ 2`.
It vanishes at every node, so the quadrature sum is `0`. But `f` is continuous, nonnegative, and
positive at any point of `[0, 1]` that is not a node (such a point exists because `[0, 1]` is
infinite), so its integral over `[0, 1]` is positive.
-/

open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_319506.main := by
  rintro ⟨m, p, w, h⟩
  have hf : ContDiff ℝ ∞ (fun x : ℝ => ∏ i, (x - p i) ^ 2) :=
    contDiff_prod fun i _ => (contDiff_id.sub contDiff_const).pow 2
  have h1 := h _ hf
  have h2 : ∑ i, w i * ∏ j, (p i - p j) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have e : ∏ j, (p i - p j) ^ 2 = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [e, mul_zero]
  rw [h2] at h1
  obtain ⟨c, hc, hcp⟩ :=
    (Set.Icc_infinite (zero_lt_one' ℝ)).exists_notMem_finset (Finset.univ.image p)
  have hpos : 0 < ∫ x in (0 : ℝ)..1, ∏ i, (x - p i) ^ 2 := by
    refine intervalIntegral.integral_pos zero_lt_one hf.continuous.continuousOn
      (fun x _ => Finset.prod_nonneg fun i _ => sq_nonneg _) ⟨c, hc, ?_⟩
    refine Finset.prod_pos fun i _ => ?_
    have hne : c - p i ≠ 0 := by
      refine sub_ne_zero.mpr fun e => hcp ?_
      rw [e]
      exact Finset.mem_image_of_mem p (Finset.mem_univ i)
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  linarith
