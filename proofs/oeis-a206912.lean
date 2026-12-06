import OMAStatements.S_oeis_a206912

private def below (n : ℕ) : Set ℕ :=
  {j | 1 ≤ j ∧ (harmonic j : ℝ) < Real.log (n + 1)}

private lemma below_lt {j n : ℕ} (h : j ∈ below n) : j < n := by
  have hj : Real.log ((j : ℝ) + 1) ≤ harmonic j := by simpa using log_add_one_le_harmonic j
  have := (Real.log_lt_log_iff (by positivity) (by positivity)).mp (hj.trans_lt h.2)
  exact_mod_cast (by linarith : (j : ℝ) < n)

private lemma log_step (x : ℝ) (hx : 0 < x) :
    Real.log (x + 1) ≤ Real.log x + x⁻¹ := by
  have h := Real.log_le_sub_one_of_pos (x := (x + 1) / x) (by positivity)
  rw [Real.log_div (by positivity) hx.ne', add_div, div_self hx.ne', one_div] at h
  linarith

open OMA.S_oeis_a206912 in
theorem OMA.solution : type_of% @OMA.S_oeis_a206912.main := by
  intro n _
  have fin (m : ℕ) : (below m).Finite :=
    (Set.finite_lt_nat m).subset fun _ h ↦ below_lt h
  have nested : below n ⊆ below (n + 1) := by
    rintro j ⟨hj, h⟩
    exact ⟨hj, h.trans_le (Real.log_le_log (by positivity) (by push_cast; linarith))⟩
  -- Except for index 1, shifting indices down by one maps the larger set into the smaller one.
  have shift : below (n + 1) ⊆ insert 1 (Nat.succ '' below n) := by
    intro j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hj.1; omega : j ≠ 0)
    by_cases hi : i = 0
    · subst i
      exact Set.mem_insert 1 _
    refine Set.mem_insert_of_mem _ ⟨i, ⟨by omega, ?_⟩, rfl⟩
    have hlt := below_lt hj
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((i : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast (by omega : i + 1 ≤ n + 1))
    have h := hj.2
    rw [harmonic_succ] at h
    push_cast at h
    linarith [log_step ((n : ℝ) + 1) (by positivity)]
  have lower := Set.ncard_le_ncard nested (fin _)
  have upper := (Set.ncard_le_ncard shift (((fin n).image Nat.succ).insert 1)).trans
    (Set.ncard_insert_le 1 _)
  rw [Set.ncard_image_of_injective _ Nat.succ_injective] at upper
  change n + 1 + (below (n + 1)).ncard = n + (below n).ncard + 1 ∨
    n + 1 + (below (n + 1)).ncard = n + (below n).ncard + 2
  omega

