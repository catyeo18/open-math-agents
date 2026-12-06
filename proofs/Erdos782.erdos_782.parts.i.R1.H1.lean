import OMAReductions.R_Erdos782_erdos_782_parts_i_R1

theorem OMA.solution :
    OMA.R_Erdos782_erdos_782_parts_i_R1.H1 := by
  rintro ⟨C, hC, hcore⟩
  refine ⟨C, hC, fun k => ?_⟩
  by_cases hk : 2 ≤ k
  · obtain ⟨r, hmono, hdiam⟩ := hcore k hk
    let gaps : Finset ℕ := (Finset.range (k - 1)).image fun i =>
      if h : i + 1 < k then
        (r ⟨i + 1, h⟩ - r ⟨i, by omega⟩) * (r ⟨i + 1, h⟩ + r ⟨i, by omega⟩)
      else 0
    have hne : gaps.Nonempty := by
      refine ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
    let d : ℕ := gaps.min' hne
    have hd_mem : d ∈ gaps := Finset.min'_mem gaps hne
    obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.mem_image.mp hd_mem
    have hj₀ : j₀ + 1 < k := by
      rw [Finset.mem_range] at hj₀_mem
      omega
    have hd_eq : d = (r ⟨j₀ + 1, hj₀⟩ - r ⟨j₀, by omega⟩) * (r ⟨j₀ + 1, hj₀⟩ + r ⟨j₀, by omega⟩) := by
      simpa [hj₀] using hj₀_eq.symm
    have hgap_sq : ∀ (i : ℕ) (hi : i + 1 < k),
        (r ⟨i + 1, hi⟩ - r ⟨i, by omega⟩) * (r ⟨i + 1, hi⟩ + r ⟨i, by omega⟩) =
        r ⟨i + 1, hi⟩ * r ⟨i + 1, hi⟩ - r ⟨i, by omega⟩ * r ⟨i, by omega⟩ := by
      intro i hi
      have hlt : r ⟨i, by omega⟩ < r ⟨i + 1, hi⟩ :=
        hmono ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp [Fin.lt_def])
      zify [hlt.le, Nat.mul_le_mul hlt.le hlt.le]
      ring
    have hd_pos : 0 < d := by
      rw [hd_eq]
      have hlt : r ⟨j₀, by omega⟩ < r ⟨j₀ + 1, hj₀⟩ :=
        hmono ⟨j₀, by omega⟩ ⟨j₀ + 1, hj₀⟩ (by simp [Fin.lt_def])
      have h1 : 0 < r ⟨j₀ + 1, hj₀⟩ - r ⟨j₀, by omega⟩ := by omega
      have h2 : 0 < r ⟨j₀ + 1, hj₀⟩ + r ⟨j₀, by omega⟩ := by omega
      exact Nat.mul_pos h1 h2
    refine ⟨fun i => if h : i < k then r ⟨i, h⟩ * r ⟨i, h⟩ else 0, d, hd_pos, ?_, ?_⟩
    · intro i hi
      simp only [dif_pos hi, Set.mem_setOf_eq]
      exact ⟨r ⟨i, hi⟩, rfl⟩
    · intro i hi
      have hi0 : i < k := by omega
      simp only [dif_pos hi, dif_pos hi0]
      have hlt : r ⟨i, hi0⟩ < r ⟨i + 1, hi⟩ :=
        hmono ⟨i, hi0⟩ ⟨i + 1, hi⟩ (by simp [Fin.lt_def])
      have hsq_le : r ⟨i, hi0⟩ * r ⟨i, hi0⟩ ≤ r ⟨i + 1, hi⟩ * r ⟨i + 1, hi⟩ :=
        Nat.mul_le_mul hlt.le hlt.le
      have hgi_mem : (r ⟨i + 1, hi⟩ - r ⟨i, hi0⟩) * (r ⟨i + 1, hi⟩ + r ⟨i, hi0⟩) ∈ gaps := by
        refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
        simp [hi]
      have hd_le : d ≤ (r ⟨i + 1, hi⟩ - r ⟨i, hi0⟩) * (r ⟨i + 1, hi⟩ + r ⟨i, hi0⟩) :=
        Finset.min'_le gaps _ hgi_mem
      have hgi_le : (r ⟨i + 1, hi⟩ - r ⟨i, hi0⟩) * (r ⟨i + 1, hi⟩ + r ⟨i, hi0⟩) ≤ d + C := by
        rw [hd_eq]
        exact hdiam i j₀ hi hj₀
      rw [hgap_sq i hi] at hd_le hgi_le
      omega
  · refine ⟨fun _ => 0, 1, Nat.one_pos, ?_, ?_⟩
    · intro i _
      exact ⟨0, by norm_num⟩
    · intro i hi
      omega
