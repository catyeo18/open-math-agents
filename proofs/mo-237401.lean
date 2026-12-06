import OMAStatements.S_mo_237401
import Mathlib

/-!
A finite computation over the 16 subsets of `Fin 2 × Fin 2`, checked by the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_237401.main := by
  refine ⟨by decide +kernel, by decide +kernel⟩
