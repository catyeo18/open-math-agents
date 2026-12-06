import OMAStatements.S_arxiv_2407_18678

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_18678.main := by
  intro a r ha hr
  let s0 : ℕ := (8 * a - 1).toNat
  have hs0_eq : (s0 : ℤ) = 8 * a - 1 := by
    dsimp [s0]
    omega
  have hs0_pos : 0 < s0 := by omega
  have hex : ∃ s : ℕ, s0 ≤ s ∧ 4 * (s : ℤ) ^ 2 * a - 4 ≥ 4 * r := by
    refine ⟨s0 + r.toNat + 1, by omega, ?_⟩
    have hr_nn : 0 ≤ r := by nlinarith
    have hs_ge : ((s0 + r.toNat + 1 : ℕ) : ℤ) ≥ r + 1 := by omega
    have h1 : (r + 1) ^ 2 ≥ r + 1 := by nlinarith
    have h2 : ((s0 + r.toNat + 1 : ℕ) : ℤ) ^ 2 ≥ (r + 1) ^ 2 := by nlinarith
    nlinarith
  classical
  let s : ℕ := Nat.find hex
  have hs : s0 ≤ s ∧ 4 * (s : ℤ) ^ 2 * a - 4 ≥ 4 * r := Nat.find_spec hex
  refine ⟨s, lt_of_lt_of_le hs0_pos hs.1, hs.2, ?_⟩
  rcases eq_or_lt_of_le hs.1 with h_eq | h_lt
  · rw [← h_eq, hs0_eq]
    nlinarith
  · let t : ℕ := s - 1
    have ht : s = t + 1 := by omega
    have ht_ge : s0 ≤ t := by omega
    have hmin : ¬ (s0 ≤ t ∧ 4 * (t : ℤ) ^ 2 * a - 4 ≥ 4 * r) :=
      Nat.find_min hex (by omega : t < s)
    have hlt_tr : 4 * ((t : ℤ) ^ 2 * a) - 4 < 4 * r := by
      by_contra h
      exact hmin ⟨ht_ge, by linarith⟩
    have htr : 4 * ((t : ℤ) ^ 2 * a) ≤ 4 * r := by omega
    have hdiff : 4 * (t : ℤ) ^ 2 * a - (4 * ((t + 1 : ℕ) : ℤ) ^ 2 * a - ((t + 1 : ℕ) : ℤ) ^ 2) =
        ((t : ℤ) - (8 * a - 1)) * ((t : ℤ) + 1) + 4 * a := by
      push_cast
      ring
    have ht_s0 : 8 * a - 1 ≤ (t : ℤ) := by omega
    have hnonneg : 0 ≤ ((t : ℤ) - (8 * a - 1)) * ((t : ℤ) + 1) + 4 * a := by nlinarith
    rw [ht]
    linarith
