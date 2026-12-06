import OMAStatements.S_mo_449793
import Mathlib

/-! A sum over the four functions `Fin 2 → Bool` is the sum of the values at `![true, true]`,
`![true, false]`, `![false, true]`, `![false, false]`; the two sums are `1 + 0 + 0 + 1` and
`0 + 1 + 1 + 0`. -/

theorem OMA.solution : type_of% @OMA.S_mo_449793.main := by
  have key : ∀ F : (Fin 2 → Bool) → ℚ, ∑ f, F f =
      F ![true, true] + F ![true, false] + F ![false, true] + F ![false, false] := by
    intro F
    rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm F, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool]
    exact (add_assoc _ _ _).symm
  refine ⟨?_, ?_⟩
  · rw [key]
    norm_num
  · rw [key]
    norm_num
