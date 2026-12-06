import OMAStatements.S_mo_124417
theorem OMA.solution : type_of% @OMA.S_mo_124417.main := by
  refine ⟨AddSubgroup.map (Int.castAddHom ℚ) (⊤ : AddSubgroup ℤ), ?_, ?_⟩
  · rw [AddSubgroup.mem_map]
    exact ⟨1, trivial, rfl⟩
  · rw [AddSubgroup.mem_map]
    rintro ⟨n, -, hn⟩
    have hn' : (n : ℚ) = 1 / 2 := hn
    rcases lt_trichotomy (n : ℤ) 0 with h | h | h
    · have h0 : (n : ℚ) < 0 := by exact_mod_cast h
      linarith
    · have h0 : (n : ℚ) = 0 := by exact_mod_cast h
      linarith
    · have h1 : (1 : ℤ) ≤ n := by omega
      have h2 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast h1
      linarith
