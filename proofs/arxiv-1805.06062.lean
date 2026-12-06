import OMAStatements.S_arxiv_1805_06062
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_06062.main := by
  intro n₁ d₁ n₂ d₂ p q h1 h2 hq
  have key : n₂ * q - d₂ * p
      = (q / d₁) * (n₂ * d₁ - n₁ * d₂) + (d₂ / d₁) * (n₁ * q - d₁ * p) := by
    field_simp
    ring
  have part1 : |n₂ * q - d₂ * p| ≤
      (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := by
    rw [key]
    calc |(q / d₁) * (n₂ * d₁ - n₁ * d₂) + (d₂ / d₁) * (n₁ * q - d₁ * p)|
        ≤ |(q / d₁) * (n₂ * d₁ - n₁ * d₂)| + |(d₂ / d₁) * (n₁ * q - d₁ * p)| :=
          abs_add_le _ _
      _ = (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := by
          rw [abs_mul, abs_mul, abs_of_pos (div_pos hq h1), abs_of_pos (div_pos h2 h1)]
  refine ⟨part1, ?_⟩
  intro e1 e2 e3
  rw [e1, mul_one] at part1
  have a : q / d₁ ≤ 1 := (div_le_one h1).2 e3
  have b : (d₂ / d₁) * |n₁ * q - d₁ * p| ≤ (d₂ / d₁) * d₁ :=
    mul_le_mul_of_nonneg_left e2 (le_of_lt (div_pos h2 h1))
  have c : (d₂ / d₁) * d₁ = d₂ := by field_simp
  linarith
