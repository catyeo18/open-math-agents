import OMAStatements.S_mo_391408
import Mathlib

/-!
For `n` in `S`, the inner sum over `S` without `n` is `μ n * M - μ n ^ 2`. Summing over `n` gives
`M ^ 2 - ∑ μ n ^ 2`, and `μ n ^ 2` is `1` for squarefree `n` and `0` otherwise, so the last sum
counts the squarefree elements of `S`. That count lies between `0` and the size of `S`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_391408.main := by
  intro N q a _ S M
  have hsq : ∑ n ∈ S, ArithmeticFunction.moebius n ^ 2 = ((S.filter Squarefree).card : ℤ) := by
    have hone : ∀ n ∈ S.filter Squarefree, ArithmeticFunction.moebius n ^ 2 = 1 := fun n hn =>
      ArithmeticFunction.moebius_sq_eq_one_of_squarefree (Finset.mem_filter.mp hn).2
    have h1 : ∑ n ∈ S.filter Squarefree, ArithmeticFunction.moebius n ^ 2 =
        ((S.filter Squarefree).card : ℤ) := by
      rw [Finset.sum_eq_card_nsmul hone, nsmul_eq_mul, mul_one]
    have h2 : ∑ n ∈ S.filter (fun n => ¬ Squarefree n), ArithmeticFunction.moebius n ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree (Finset.mem_filter.mp hn).2]
      exact zero_pow two_ne_zero
    have h3 := Finset.sum_filter_add_sum_filter_not S Squarefree
      (fun n => ArithmeticFunction.moebius n ^ 2)
    linarith
  have key : OMA.S_mo_391408.offDiagonal S = M ^ 2 - ((S.filter Squarefree).card : ℤ) := by
    show ∑ n ∈ S, ∑ m ∈ S.erase n, ArithmeticFunction.moebius n * ArithmeticFunction.moebius m =
      (∑ n ∈ S, ArithmeticFunction.moebius n) ^ 2 - ((S.filter Squarefree).card : ℤ)
    have h3 : ∀ n ∈ S, ∑ m ∈ S.erase n,
        ArithmeticFunction.moebius n * ArithmeticFunction.moebius m =
        ArithmeticFunction.moebius n * (∑ m ∈ S, ArithmeticFunction.moebius m) -
          ArithmeticFunction.moebius n ^ 2 := by
      intro n hn
      have h4 : ArithmeticFunction.moebius n + ∑ m ∈ S.erase n, ArithmeticFunction.moebius m =
          ∑ m ∈ S, ArithmeticFunction.moebius m := Finset.add_sum_erase S _ hn
      rw [← Finset.mul_sum, eq_sub_of_add_eq' h4, mul_sub, pow_two]
    rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib, ← Finset.sum_mul, hsq, pow_two]
  refine ⟨key, ?_, ?_⟩
  · rw [key]
    have h2 : ((S.filter Squarefree).card : ℤ) ≤ (S.card : ℤ) := by
      exact_mod_cast Finset.card_filter_le S Squarefree
    linarith
  · rw [key]
    have h3 : (0 : ℤ) ≤ ((S.filter Squarefree).card : ℤ) := Int.natCast_nonneg _
    linarith
