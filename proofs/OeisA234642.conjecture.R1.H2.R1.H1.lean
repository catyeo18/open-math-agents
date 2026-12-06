import OMAReductions.R_OeisA234642_conjecture_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_OeisA234642_conjecture_R1_H2_R1.H1 := by
  intro m hm hpp
  rcases hpp with rfl | hpp
  · exact ⟨5, by decide, by decide, by decide⟩
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [pow_succ] at hm
    exact (Nat.not_even_iff_odd.mpr hm) (even_two.mul_left _)
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rcases Nat.lt_or_ge p 5 with hp5 | hp5
  · -- p = 3: u = 5 * 3^(j+1)
    have h3 : p = 3 := by
      interval_cases p <;> first | rfl | exact absurd hp (by decide)
    subst h3
    refine ⟨5 * 3 ^ (j + 1), Odd.mul (by decide) (by decide : Odd 3).pow, by
      have : 0 < 3 ^ (j + 1) := by positivity
      omega, ?_⟩
    have htot : (5 * 3 ^ (j + 1)).totient = 8 * 3 ^ j := by
      rw [Nat.totient_mul (by
        exact Nat.Coprime.pow_right _ (by decide)), Nat.totient_prime_pow_succ Nat.prime_three]
      have : Nat.totient 5 = 4 := by decide
      rw [this]; ring
    rw [htot]
    have hdiv : 8 * 3 ^ j / 2 = 4 * 3 ^ j := by omega
    rw [hdiv]
    have hsplit : 5 * 3 ^ (j + 1) = 4 * 3 ^ j * 3 + 3 * 3 ^ j := by ring
    have hpos : 0 < 3 ^ j := by positivity
    rw [hsplit, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    ring
  · -- p ≥ 5: u = p^(j+2)
    refine ⟨p ^ (j + 1 + 1), hodd.pow, ?_, ?_⟩
    · calc 2 < p := by omega
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (j + 1 + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have htot : (p ^ (j + 1 + 1)).totient = p ^ (j + 1) * (p - 1) :=
      Nat.totient_prime_pow_succ hp (j + 1)
    obtain ⟨h, hh⟩ := hodd
    have hpm : p - 1 = 2 * h := by omega
    rw [htot, hpm]
    have hpk : 0 < p ^ (j + 1) := pow_pos hp.pos _
    have hdiv : p ^ (j + 1) * (2 * h) / 2 = p ^ (j + 1) * h := by
      rw [show p ^ (j + 1) * (2 * h) = 2 * (p ^ (j + 1) * h) by ring]; omega
    rw [hdiv]
    have hh2 : 2 ≤ h := by omega
    have hlt : p ^ (j + 1) < p ^ (j + 1) * h :=
      calc p ^ (j + 1) = p ^ (j + 1) * 1 := (mul_one _).symm
        _ < p ^ (j + 1) * h := Nat.mul_lt_mul_of_pos_left (by omega) hpk
    have hsplit : p ^ (j + 1 + 1) = p ^ (j + 1) * h * 2 + p ^ (j + 1) := by
      rw [pow_succ, hh]; ring
    rw [hsplit, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
