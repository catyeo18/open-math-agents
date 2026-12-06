import OMAStatements.S_mo_394858
import Mathlib

/-!
The statement is false as formalised: take n = 2, a = (1, √2), ε = 1/10.
The family is ℚ-independent and algebraic, but every Dirichlet approximant s of √2
(|√2 - s| < 1/den(s)^2, infinitely many) gives the tuple (1, s) with q = den(s),
and 1/den^2 ≤ 1/den^(1.6), so the set is infinite.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394858.main) := by
  intro h
  have hlin : LinearIndependent ℚ ![(1 : ℝ), Real.sqrt 2] := by
    rw [LinearIndependent.pair_iff' one_ne_zero]
    intro a ha
    rw [Rat.smul_def, mul_one] at ha
    exact irrational_sqrt_two ⟨a, ha⟩
  have halg : ∀ i, IsAlgebraic ℚ (![(1 : ℝ), Real.sqrt 2] i) := by
    intro i
    fin_cases i
    · exact isAlgebraic_one
    · refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, Polynomial.X_pow_sub_C_ne_zero (by norm_num) _, ?_⟩
      simp
  have hfin := h 2 (by norm_num) ![(1 : ℝ), Real.sqrt 2] (1 / 10) hlin halg (by norm_num)
  have hS := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational irrational_sqrt_two
  have hinj : Function.Injective (fun s : ℚ => (![1, s] : Fin 2 → ℚ)) := by
    intro s t hst
    exact congrFun hst 1
  refine (Set.Infinite.mono ?_ (hS.image hinj.injOn)) hfin
  rintro _ ⟨s, hs, rfl⟩
  have hd : (1 : ℝ) ≤ (s.den : ℝ) := Nat.one_le_cast.2 s.den_pos
  refine ⟨s.den, ![(s.den : ℤ), s.num], s.den_pos, ?_⟩
  intro i
  fin_cases i
  · refine ⟨?_, ?_⟩
    · show ((1 : ℚ) : ℝ) = ((s.den : ℤ) : ℝ) / ((s.den : ℕ) : ℝ)
      rw [Rat.cast_one, Int.cast_natCast, div_self (Nat.cast_ne_zero.2 s.den_ne_zero)]
    · show |(1 : ℝ) - ((1 : ℚ) : ℝ)| ≤ _
      rw [Rat.cast_one, sub_self, abs_zero]
      positivity
  · refine ⟨?_, ?_⟩
    · show (s : ℝ) = ((s.num : ℤ) : ℝ) / ((s.den : ℕ) : ℝ)
      exact Rat.cast_def s
    · show |Real.sqrt 2 - (s : ℝ)| ≤ 1 / ((s.den : ℕ) : ℝ) ^ (1 + 1 / ((2 : ℕ) : ℝ) + 1 / 10)
      have h2 : ((s.den : ℕ) : ℝ) ^ (1 + 1 / ((2 : ℕ) : ℝ) + 1 / 10) ≤ ((s.den : ℕ) : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
      calc |Real.sqrt 2 - (s : ℝ)| ≤ 1 / ((s.den : ℕ) : ℝ) ^ (2 : ℕ) := le_of_lt hs
        _ ≤ _ := one_div_le_one_div_of_le (by positivity) h2
