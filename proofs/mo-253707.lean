import OMAStatements.S_mo_253707
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_253707.main := by
  intro p hp
  exact ZMod.isCyclic_units_prime hp.out
