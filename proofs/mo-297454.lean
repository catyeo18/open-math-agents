import OMAStatements.S_mo_297454
import Mathlib

/-!
With `s = √(1 + x ^ 2)` one has `sin (arctan x) = x / s` and `cos (arctan x) = 1 / s`, so the
double-angle formula gives `2 x / (s * s) = 2 x / (1 + x ^ 2)`. The second identity is the
agreement of the real arctangent with the complex one, which is defined by this logarithm.
-/

theorem OMA.solution : type_of% @OMA.S_mo_297454.main := by
  intro x
  constructor
  · have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have hs : Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) = 1 + x ^ 2 :=
      Real.mul_self_sqrt hpos.le
    have key : 2 * (x / Real.sqrt (1 + x ^ 2)) * (1 / Real.sqrt (1 + x ^ 2)) =
        2 * x / (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) := by
      rw [mul_assoc, div_mul_div_comm, mul_one, mul_div_assoc]
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, key, hs]
  · exact Complex.ofReal_arctan x
