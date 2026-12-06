import OMAStatements.S_mo_450112

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_450112.main := by
  refine ⟨(-3125 : ℚ[X])*X^32 + (3125 : ℚ[X])*X^28 + (-4375 : ℚ[X])*X^24 + (2750 : ℚ[X])*X^20 + (-2025 : ℚ[X])*X^16 + (851 : ℚ[X])*X^12 + (-405 : ℚ[X])*X^8 + (110 : ℚ[X])*X^4 + (-35 : ℚ[X])*X^0, ?_⟩
  unfold OMA.S_mo_450112.approximation
  ring
