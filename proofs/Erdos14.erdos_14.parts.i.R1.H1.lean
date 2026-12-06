import OMAReductions.R_Erdos14_erdos_14_parts_i_R1

open Asymptotics Filter Erdos14
open scoped Classical

private lemma exists_not_mem_allUniqueSums_le_six (A : Set ℕ) :
    ∃ n ∈ Set.Icc 1 6, n ∉ allUniqueSums A := by
  by_contra hall
  push Not at hall
  have h1 : 1 ∈ allUniqueSums A := hall 1 ⟨by omega, by omega⟩
  have h2 : 2 ∈ allUniqueSums A := hall 2 ⟨by omega, by omega⟩
  have h3 : 3 ∈ allUniqueSums A := hall 3 ⟨by omega, by omega⟩
  have h4 : 4 ∈ allUniqueSums A := hall 4 ⟨by omega, by omega⟩
  have h5 : 5 ∈ allUniqueSums A := hall 5 ⟨by omega, by omega⟩
  have h6 : 6 ∈ allUniqueSums A := hall 6 ⟨by omega, by omega⟩
  -- From 1 ∈ allUniqueSums A: 0 ∈ A and 1 ∈ A
  obtain ⟨⟨a1, b1⟩, ha1, hb1, hab1, _⟩ := h1
  have h0A : 0 ∈ A := by
    have : a1 = 0 ∨ b1 = 0 := by omega
    rcases this with rfl | rfl <;> assumption
  have h1A : 1 ∈ A := by
    have : a1 = 1 ∨ b1 = 1 := by omega
    rcases this with rfl | rfl <;> assumption
  -- From 2 ∈ allUniqueSums A and 1 + 1 = 2: 2 ∉ A
  have h2nA : 2 ∉ A := by
    intro h2A
    obtain ⟨⟨a2, b2⟩, ha2, hb2, hab2, huniq2⟩ := h2
    have u1 := huniq2 1 h1A 1 h1A (by omega)
    have u2 := huniq2 0 h0A 2 h2A (by omega)
    omega
  -- From 3 ∈ allUniqueSums A and 2 ∉ A: 3 ∈ A
  have h3A : 3 ∈ A := by
    obtain ⟨⟨a3, b3⟩, ha3, hb3, hab3, _⟩ := h3
    have : a3 = 3 ∨ b3 = 3 ∨ a3 = 2 ∨ b3 = 2 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact ha3
    · exact hb3
    · exact (h2nA ha3).elim
    · exact (h2nA hb3).elim
  -- From 4 ∈ allUniqueSums A and 1 + 3 = 4: 4 ∉ A
  have h4nA : 4 ∉ A := by
    intro h4A
    obtain ⟨⟨a4, b4⟩, ha4, hb4, hab4, huniq4⟩ := h4
    have u1 := huniq4 1 h1A 3 h3A (by omega)
    have u2 := huniq4 0 h0A 4 h4A (by omega)
    omega
  -- From 5 ∈ allUniqueSums A and 2, 4 ∉ A: 5 ∈ A
  have h5A : 5 ∈ A := by
    obtain ⟨⟨a5, b5⟩, ha5, hb5, hab5, _⟩ := h5
    have : a5 = 5 ∨ b5 = 5 ∨ a5 = 2 ∨ b5 = 2 ∨ a5 = 4 ∨ b5 = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha5
    · exact hb5
    · exact (h2nA ha5).elim
    · exact (h2nA hb5).elim
    · exact (h4nA ha5).elim
    · exact (h4nA hb5).elim
  -- Contradiction at 6: both 1 + 5 = 6 and 3 + 3 = 6
  obtain ⟨⟨a6, b6⟩, _, _, _, huniq6⟩ := h6
  have u1 := huniq6 1 h1A 5 h5A (by omega)
  have u2 := huniq6 3 h3A 3 h3A (by omega)
  omega

private lemma nonUniqueSumCount_eq_card (A : Set ℕ) (N : ℕ) :
    nonUniqueSumCount A N =
      (((Finset.Icc 1 N).filter (fun n =>
        ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
          ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a))).card : ℝ) := by
  unfold nonUniqueSumCount
  congr 1
  have hset : (Set.Icc 1 N \ allUniqueSums A) =
      (((Finset.Icc 1 N).filter (fun n =>
        ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
          ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a))) : Set ℕ) := by
    ext n
    simp only [Set.mem_diff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
      allUniqueSums, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hIcc, hnot⟩
      refine ⟨hIcc, fun ⟨a, ha, b, hb, hab, huniq⟩ => hnot ⟨⟨a, b⟩, ha, hb, hab, huniq⟩⟩
    · rintro ⟨hIcc, hnot⟩
      refine ⟨hIcc, fun ⟨⟨a, b⟩, ha, hb, hab, huniq⟩ => hnot ⟨a, ha, b, hb, hab, huniq⟩⟩
  rw [hset, Set.ncard_coe_finset]

theorem OMA.solution : OMA.R_Erdos14_erdos_14_parts_i_R1.H1 := by
  intro h2 A ε hε
  by_cases hε_half : (1 : ℝ) / 2 ≤ ε
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨6, fun N hN => ?_⟩⟩
    obtain ⟨n, ⟨hn1, hn6⟩, hn_not⟩ := exists_not_mem_allUniqueSums_le_six A
    have h1le : (1 : ℝ) ≤ nonUniqueSumCount A N := by
      unfold nonUniqueSumCount
      have hne : (Set.Icc 1 N \ allUniqueSums A).Nonempty :=
        ⟨n, ⟨hn1, le_trans hn6 hN⟩, hn_not⟩
      have hfin : (Set.Icc 1 N \ allUniqueSums A).Finite :=
        (Set.finite_Icc 1 N).diff
      have hpos : 0 < (Set.Icc 1 N \ allUniqueSums A).ncard :=
        Set.ncard_pos hfin |>.mpr hne
      exact_mod_cast hpos
    have hN_pos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hrpow_nonneg : 0 ≤ almostSquareRoot ε N := by
      unfold almostSquareRoot
      exact Real.rpow_nonneg (by positivity) _
    have hrpow_le1 : almostSquareRoot ε N ≤ 1 := by
      unfold almostSquareRoot
      exact Real.rpow_le_one_of_one_le_of_nonpos hN_pos (by linarith)
    have hnonneg : 0 ≤ nonUniqueSumCount A N := by linarith
    simp only [Real.norm_eq_abs, abs_of_nonneg hrpow_nonneg, abs_of_nonneg hnonneg, one_mul]
    linarith
  · push Not at hε_half
    obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hε
    let m : ℕ := max (m₀ + 1) 3
    have hm3 : 3 ≤ m := le_max_right _ _
    have hinv_le : (1 : ℝ) / (m : ℝ) ≤ ε := by
      have hm_ge : (m₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (le_max_left (m₀ + 1) 3)
      have h1 : (1 : ℝ) / (m : ℝ) ≤ 1 / ((m₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hm_ge
      linarith
    obtain ⟨C, N₀, hC1, hbound⟩ := h2 A m hm3
    rw [Asymptotics.isBigO_iff]
    refine ⟨(C : ℝ), Filter.eventually_atTop.mpr ⟨max N₀ 1, fun N hN => ?_⟩⟩
    have hN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hN_pos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hpow := hbound N hN₀
    have hpow_real : ((N : ℝ)) ^ (m - 2) ≤ ((C : ℝ) * nonUniqueSumCount A N) ^ (2 * m) := by
      rw [nonUniqueSumCount_eq_card]
      exact_mod_cast hpow
    have hnonneg_U : 0 ≤ nonUniqueSumCount A N := by
      unfold nonUniqueSumCount; positivity
    have hnonneg_rhs : 0 ≤ (C : ℝ) * nonUniqueSumCount A N := by positivity
    have h2m_pos : 0 < 2 * m := by omega
    have hrpow_le : (N : ℝ) ^ (((m : ℝ) - 2) / (2 * (m : ℝ))) ≤ (C : ℝ) * nonUniqueSumCount A N := by
      by_contra hgt
      push Not at hgt
      have hlt_pow : ((C : ℝ) * nonUniqueSumCount A N) ^ (2 * m) <
          ((N : ℝ) ^ (((m : ℝ) - 2) / (2 * (m : ℝ)))) ^ (2 * m) :=
        pow_lt_pow_left₀ hgt hnonneg_rhs h2m_pos.ne'
      have heq_pow : ((N : ℝ) ^ (((m : ℝ) - 2) / (2 * (m : ℝ)))) ^ (2 * m) = (N : ℝ) ^ (m - 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have hexp : (((m : ℝ) - 2) / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = ((m - 2 : ℕ) : ℝ) := by
          have hm_ne : (m : ℝ) ≠ 0 := by positivity
          rw [Nat.cast_sub (by omega : 2 ≤ m)]
          push_cast
          field_simp
        rw [hexp, Real.rpow_natCast]
      rw [heq_pow] at hlt_pow
      linarith
    have hexp_le : (1 : ℝ) / 2 - ε ≤ ((m : ℝ) - 2) / (2 * (m : ℝ)) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have heq : ((m : ℝ) - 2) / (2 * (m : ℝ)) = 1 / 2 - 1 / (m : ℝ) := by
        field_simp
      linarith
    have hmono : almostSquareRoot ε N ≤ (N : ℝ) ^ (((m : ℝ) - 2) / (2 * (m : ℝ))) := by
      unfold almostSquareRoot
      exact Real.rpow_le_rpow_of_exponent_le hN_pos hexp_le
    have hrpow_nonneg : 0 ≤ almostSquareRoot ε N := by
      unfold almostSquareRoot
      exact Real.rpow_nonneg (by positivity) _
    simp only [Real.norm_eq_abs, abs_of_nonneg hrpow_nonneg, abs_of_nonneg hnonneg_U]
    linarith
