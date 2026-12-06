import OMAReductions.R_oeis_a254311_R1
import Mathlib

-- Step oeis-a254311.R1.H1: hypothesis H1 of reduction oeis-a254311.R1 (injectivity of the array).
-- Credit: @YevhenDiachenko0
-- Credit: the proof plan (the numerator is divisible by 6, the 2-adic valuation of `6 A n k - 4`
-- is `n` because `a n ≥ 2 n`, and `A` is increasing in `k` inside a row) follows the docstring of
-- the reduction oeis-a254311.R1 by @perturbedmuffin.

namespace OMA.K1A254311
open OMA.S_oeis_a254311

/-- The correction term in the numerator of `A n k`. -/
noncomputable def c (n : ℕ) : ℤ := (3 - (-1) ^ a n) * (1 - (-1) ^ n) / 2

/-- The numerator of `A n k`. -/
noncomputable def N (n k : ℕ) : ℤ := 2 ^ a n * (6 * (k : ℤ) - c n) - 2 ^ n + 4

theorem A_eq (n k : ℕ) : A n k = N n k / 6 := rfl

/-- `a n ≥ 2 n`, since `log 3 ≥ 2 log (3/2)`. -/
theorem a_ge (n : ℕ) : 2 * n ≤ a n := by
  unfold a
  apply Nat.le_floor
  have hl : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have h94 : 2 * Real.log (3 / 2) ≤ Real.log 3 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by positivity) (by norm_num)
  rw [le_div_iff₀ hl]
  push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem two_pow_mod3 (m : ℕ) : ∃ u : ℤ, (2 : ℤ) ^ m = 3 * u + (-1) ^ m := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨2 * u + (-1) ^ m, by rw [pow_succ, pow_succ, hu]; ring⟩

theorem two_pow_even (m : ℕ) (hm : 1 ≤ m) : ∃ w : ℤ, (2 : ℤ) ^ m = 2 * w :=
  ⟨2 ^ (m - 1), by rw [← pow_succ']; congr 1; omega⟩

theorem six_dvd (n k : ℕ) (hn : 1 ≤ n) : (6 : ℤ) ∣ N n k := by
  have he : 2 ≤ a n := by have := a_ge n; omega
  obtain ⟨u, hu⟩ := two_pow_mod3 (a n)
  obtain ⟨v, hv⟩ := two_pow_mod3 n
  obtain ⟨w, hw⟩ := two_pow_even (a n) (by omega)
  obtain ⟨z, hz⟩ := two_pow_even n hn
  have hsplit : N n k = 6 * (2 ^ a n * (k : ℤ)) - c n * 2 ^ a n - 2 ^ n + 4 := by
    unfold N; ring
  rw [hsplit]
  generalize (2 : ℤ) ^ a n * (k : ℤ) = W
  unfold c
  rcases Nat.even_or_odd n with hne | hno <;> rcases Nat.even_or_odd (a n) with hae | hao
  · rw [hne.neg_one_pow, hae.neg_one_pow] at *
    norm_num
    generalize (2 : ℤ) ^ a n = E at *
    generalize (2 : ℤ) ^ n = F at *
    omega
  · rw [hne.neg_one_pow, hao.neg_one_pow] at *
    norm_num
    generalize (2 : ℤ) ^ a n = E at *
    generalize (2 : ℤ) ^ n = F at *
    omega
  · rw [hno.neg_one_pow, hae.neg_one_pow] at *
    norm_num
    generalize (2 : ℤ) ^ a n = E at *
    generalize (2 : ℤ) ^ n = F at *
    omega
  · rw [hno.neg_one_pow, hao.neg_one_pow] at *
    norm_num
    generalize (2 : ℤ) ^ a n = E at *
    generalize (2 : ℤ) ^ n = F at *
    omega

theorem six_A (n k : ℕ) (hn : 1 ≤ n) : 6 * A n k = N n k := by
  rw [A_eq]; exact Int.mul_ediv_cancel' (six_dvd n k hn)

/-- `6 A n k - 4 = 2 ^ n * (odd)`. -/
theorem key (n k : ℕ) (hn : 1 ≤ n) :
    6 * A n k - 4 = 2 ^ n * (2 * (2 ^ (a n - n - 1) * (6 * (k : ℤ) - c n)) - 1) := by
  have he := a_ge n
  rw [six_A n k hn]
  unfold N
  have hsplit : (2 : ℤ) ^ a n = 2 ^ n * (2 * 2 ^ (a n - n - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hsplit]; ring

theorem pow_odd_inj (n m : ℕ) (o o' : ℤ) (ho : Odd o) (ho' : Odd o')
    (h : 2 ^ n * o = 2 ^ m * o') : n = m := by
  have aux : ∀ n m : ℕ, ∀ o o' : ℤ, Odd o → n < m → 2 ^ n * o = 2 ^ m * o' → False := by
    intro n m o o' ho hlt h
    have hm : (2 : ℤ) ^ m = 2 ^ n * (2 * 2 ^ (m - n - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [hm, mul_assoc] at h
    have h2 := mul_left_cancel₀ (pow_ne_zero n (two_ne_zero : (2 : ℤ) ≠ 0)) h
    rw [mul_assoc] at h2
    exact (Int.not_even_iff_odd.mpr ho) ⟨2 ^ (m - n - 1) * o', by rw [h2]; ring⟩
  rcases lt_trichotomy n m with hlt | heq | hgt
  · exact (aux n m o o' ho hlt h).elim
  · exact heq
  · exact (aux m n o' o ho' hgt h.symm).elim

theorem h1 : ∀ p q : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 → 1 ≤ q.1 → 1 ≤ q.2 →
    A p.1 p.2 = A q.1 q.2 → p = q := by
  rintro ⟨n, k⟩ ⟨m, l⟩ hn _ hm _ h
  simp only at hn hm h ⊢
  have hk := key n k hn
  have hl := key m l hm
  have hnm : n = m := by
    refine pow_odd_inj n m (2 * (2 ^ (a n - n - 1) * (6 * (k : ℤ) - c n)) - 1)
      (2 * (2 ^ (a m - m - 1) * (6 * (l : ℤ) - c m)) - 1)
      ⟨2 ^ (a n - n - 1) * (6 * (k : ℤ) - c n) - 1, by ring⟩
      ⟨2 ^ (a m - m - 1) * (6 * (l : ℤ) - c m) - 1, by ring⟩ ?_
    rw [← hk, ← hl, h]
  subst hnm
  have h6 : N n k = N n l := by rw [← six_A n k hn, ← six_A n l hn, h]
  unfold N at h6
  have h7 : (2 : ℤ) ^ a n * (6 * (k : ℤ) - c n) = 2 ^ a n * (6 * (l : ℤ) - c n) := by linarith
  have h8 := mul_left_cancel₀ (pow_ne_zero (a n) (two_ne_zero : (2 : ℤ) ≠ 0)) h7
  have h9 : (k : ℤ) = l := by linarith
  rw [Nat.cast_inj.mp h9]

end OMA.K1A254311

theorem OMA.solution : OMA.R_oeis_a254311_R1.H1 := OMA.K1A254311.h1
