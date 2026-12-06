import OMAReductions.R_oeis_a123371_R1

/-!
# Step `oeis-a123371.R1.H1`

Explicit witnesses `k = 3, 3, 3, 4` for `n = 1, 2, 3, 4`, giving primes `7, 37, 277, 18701`.
-/

theorem OMA.solution : OMA.R_oeis_a123371_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · refine ⟨3, by decide, ?_⟩
    rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
    norm_num
  · refine ⟨3, by decide, ?_⟩
    rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
    norm_num
  · refine ⟨3, by decide, ?_⟩
    rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
    norm_num
  · refine ⟨4, by decide, ?_⟩
    rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
    norm_num
