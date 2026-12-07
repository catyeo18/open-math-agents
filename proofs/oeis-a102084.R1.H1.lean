import OMAReductions.R_oeis_a102084_R1

theorem OMA.solution : OMA.R_oeis_a102084_R1.H1 := by
  have h : ∀ n ∈ List.range' 2 1000, ∃ p ∈ List.range 74, 2 ≤ p ∧ 2 ≤ 2 * n - p ∧
      (∀ m < 45, m ≤ 1 ∨ p < m * m ∨ ¬p % m = 0) ∧
      (∀ m < 45, m ≤ 1 ∨ 2 * n - p < m * m ∨ ¬(2 * n - p) % m = 0) := by
    decide +kernel
  have prime_of : ∀ q : ℕ, 2 ≤ q → q < 2025 → (∀ m < 45, m ≤ 1 ∨ q < m * m ∨ ¬q % m = 0) → q.Prime := by
    intro q hq hq45 hd
    refine Nat.prime_def_le_sqrt.2 ⟨hq, fun m hm hs => ?_⟩
    have hbm := hd m (hs.trans_lt (Nat.sqrt_lt.2 hq45))
    rw [Nat.dvd_iff_mod_eq_zero]
    have hle := Nat.le_sqrt.1 hs
    omega
  intro n h1 h2
  obtain ⟨p, hp, h2p, h2q, hp1, hp2⟩ := h n (List.mem_range'.2 ⟨n - 2, by omega, by omega⟩)
  exact ⟨p, 2 * n - p, prime_of p h2p (by omega) hp1, prime_of (2 * n - p) h2q (by omega) hp2, by omega⟩
