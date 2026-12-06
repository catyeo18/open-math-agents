import OMAReductions.R_oeis_a251865_R1

-- Credit: @DTitovAI

/-!
Mathlib gives the order of one plus four times an odd integer modulo a
power of two. Negating handles the residue three modulo eight because
the relevant powers are even. At modulus eight the lower bound follows
directly from the residue.
-/

private theorem order_of_residue_five (z : ℤ) (hz : z % 8 = 5) (n : ℕ) :
    orderOf (z : ZMod (2 ^ (n + 2))) = 2 ^ n := by
  let a : ℤ := 2 * (z / 8) + 1
  have ha : Odd a := ⟨z / 8, rfl⟩
  have hform : z = 1 + 4 * a := by dsimp [a]; omega
  rw [hform]
  push_cast
  exact ZMod.orderOf_one_add_four_mul a ha n

theorem OMA.solution : OMA.R_oeis_a251865_R1.H2 := by
  intro m j hm hj
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
  have hexponent : Monoid.exponent (ZMod (2 ^ (n + 3)))ˣ = 2 ^ (n + 1) := by
    rw [← ArithmeticFunction.carmichael_eq_exponent' (2 ^ (n + 3)),
      ArithmeticFunction.carmichael_two_pow_of_ne_two (by omega : n + 3 ≠ 2),
      show n + 3 - 2 = n + 1 by omega]
  rw [hexponent]
  rcases hm with hthree | hfive
  · let x : ZMod (2 ^ (n + 3)) := (m : ℕ)
    change orderOf x = 2 ^ (n + 1)
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hthree' : (m : ℤ) % 8 = 3 := by exact_mod_cast hthree
    have hneg : orderOf (-x) = 2 ^ (n + 1) := by
      simpa only [Int.cast_neg, Int.cast_natCast, x] using
        order_of_residue_five (- (m : ℤ)) (by omega) (n + 1)
    have samePower (k : ℕ) (hk : 0 < k) : (-x) ^ (2 ^ k) = x ^ (2 ^ k) := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [show (2 : ℕ) ^ (q + 1) = 2 * 2 ^ q by rw [pow_succ']]
      simp only [pow_mul, neg_sq]
    have hfull : x ^ (2 ^ (n + 1)) = 1 := by
      have h := pow_orderOf_eq_one (-x)
      rw [hneg, samePower (n + 1) (by omega)] at h
      exact h
    apply orderOf_eq_prime_pow ?_ hfull
    intro hsmall
    by_cases hn : n = 0
    · subst n
      have heq : (m : ZMod 8) = (1 : ZMod 8) := by simpa [x] using hsmall
      have hmod := (ZMod.natCast_eq_natCast_iff' m 1 8).mp (by simpa using heq)
      omega
    · have hsmallNeg : (-x) ^ (2 ^ n) = 1 := by
        rw [samePower n (Nat.pos_of_ne_zero hn), hsmall]
      have hdiv : 2 ^ (n + 1) ∣ 2 ^ n := hneg ▸ orderOf_dvd_of_pow_eq_one hsmallNeg
      have hle := Nat.le_of_dvd (by positivity : 0 < (2 : ℕ) ^ n) hdiv
      exact (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ))
        (Nat.lt_succ_self n)).not_ge hle
  · have hfive' : (m : ℤ) % 8 = 5 := by exact_mod_cast hfive
    simpa only [Int.cast_natCast] using order_of_residue_five (m : ℤ) hfive' (n + 1)
