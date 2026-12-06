import OMAStatements.S_mo_334241
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334241.main := by
  intro R _ I h
  ext x
  simp only [Set.mem_setOf_eq, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨hxI, hxs⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hxs
    refine ⟨a, ?_, mul_comm _ _⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact hxI
  · rintro ⟨y, hy, rfl⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hy
    refine ⟨by rw [mul_comm]; exact hy, Ideal.mem_span_singleton'.2 ⟨y, mul_comm _ _⟩⟩
