import OMAReductions.R_oeis_a035050_R1

-- The first proof is due to @prathameshnium. Each prime below serves an
-- interval of exponents because its predecessor has a large power of two.
private def numerator (n : ℕ) : ℕ :=
  if n ≤ 1 then 2 else if n ≤ 2 then 4 else if n ≤ 4 then 16
  else if n ≤ 8 then 256 else if n ≤ 16 then 65536 else 3221225472

private def multiplier (n : ℕ) : ℕ := numerator n / 2 ^ n

private def primes : List ℕ := [3, 5, 17, 257, 65537, 3221225473]

private theorem last_prime : Nat.Prime 3221225473 := by
  apply lucas_primality _ (5 : ZMod 3221225473)
  · change (5 : ZMod 3221225473) ^ 3221225472 = 1
    reduce_mod_char
  · intro q hq hd
    change q ∣ 3 * 2 ^ 30 at hd
    rcases hq.dvd_mul.mp hd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h
      change (5 : ZMod 3221225473) ^ 1073741824 ≠ 1
      reduce_mod_char
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
      change (5 : ZMod 3221225473) ^ 1610612736 ≠ 1
      reduce_mod_char
      decide

private theorem primes_checked (p : ℕ) (hp : p ∈ primes) : p.Prime := by
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact last_prime | norm_num

theorem OMA.solution : OMA.R_oeis_a035050_R1.H1 := by
  have cover : ∀ n ∈ Finset.Icc 1 30,
      1 ≤ multiplier n ∧ multiplier n < 2 ^ n ∧ multiplier n * 2 ^ n + 1 ∈ primes := by
    decide +kernel
  intro n lower upper
  obtain ⟨positive, bounded, member⟩ := cover n (Finset.mem_Icc.mpr ⟨lower, upper⟩)
  exact ⟨multiplier n, positive, bounded, primes_checked _ member⟩
