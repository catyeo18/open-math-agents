import OMAStatements.S_mo_83084
import Mathlib

/-!
We have sqrt a * sqrt c = sqrt (a c) > 0 and |b| <= sqrt (a c) since b^2 <= a c.
Hence |b / sqrt(a c)| <= 1, and squaring gives the second claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_83084.main := by
  intro a b c ha hc h
  have hD : Real.sqrt a * Real.sqrt c = Real.sqrt (a * c) := (Real.sqrt_mul ha.le c).symm
  have hpos : 0 < Real.sqrt (a * c) := Real.sqrt_pos.2 (mul_pos ha hc)
  have hb : |b| ≤ Real.sqrt (a * c) := Real.abs_le_sqrt h
  have h1 : |b / (Real.sqrt a * Real.sqrt c)| ≤ 1 := by
    rw [hD, abs_div, abs_of_pos hpos, div_le_one hpos]
    exact hb
  refine ⟨h1, ?_⟩
  have h2 : (b / (Real.sqrt a * Real.sqrt c)) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) h1
  linarith
