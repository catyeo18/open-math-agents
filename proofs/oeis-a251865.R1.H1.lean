import OMAReductions.R_oeis_a251865_R1

/-! Step oeis-a251865.R1.H1: a primitive root modulo `p ^ 2` (`p` an odd prime) has maximal order
modulo every `p ^ j`, `j ≥ 2`.

The exponent of `(ZMod (p ^ j))ˣ` is `φ (p ^ j) = p ^ (j - 1) * (p - 1)` (the unit group is cyclic).
The order `d` of `m` modulo `p ^ j` divides it (Euler) and is a multiple of the order `p * (p - 1)`
modulo `p ^ 2`, so `d = (p - 1) * p ^ i`. With `x = m ^ (p - 1)`, `x - 1` is divisible by `p` but not
by `p ^ 2`, and lifting the exponent gives `v_p (x ^ (p ^ (j - 2)) - 1) = j - 1`: so `d` does not
divide `p ^ (j - 2) * (p - 1)`, and `i = j - 1`. -/

theorem OMA.solution : OMA.R_oeis_a251865_R1.H1 := by
  intro p m j hp hp2 hord hj
  haveI := Fact.mk hp
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hcop2 : Nat.Coprime m (p ^ 2) := by
    have hne : orderOf (m : ZMod (p ^ 2)) ≠ 0 := by
      rw [hord]; exact Nat.mul_ne_zero (by omega) (by omega)
    haveI : NeZero (p ^ 2) := ⟨by positivity⟩
    exact (ZMod.isUnit_iff_coprime m (p ^ 2)).mp (orderOf_ne_zero_iff.mp hne).isUnit
  have hcop : Nat.Coprime m p := Nat.Coprime.coprime_dvd_right (dvd_pow_self p two_ne_zero) hcop2
  have hcopj : Nat.Coprime m (p ^ j) := Nat.Coprime.pow_right j hcop
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hcop
    exact hp.one_lt.ne' hcop
  have hexp : Monoid.exponent (ZMod (p ^ j))ˣ = p ^ (j - 1) * (p - 1) := by
    haveI : NeZero (p ^ j) := ⟨by positivity⟩
    rw [← ArithmeticFunction.carmichael_eq_exponent' (p ^ j),
      ArithmeticFunction.carmichael_pow_of_prime_ne_two j hp hp2, Nat.totient_prime_pow hp (by omega)]
  rw [hexp]
  -- the order divides `φ (p ^ j)`
  have hB1 : orderOf (m : ZMod (p ^ j)) ∣ p ^ (j - 1) * (p - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    have h := Nat.ModEq.pow_totient hcopj
    rw [Nat.totient_prime_pow hp (by omega)] at h
    have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    push_cast at h'
    exact h'
  -- the order is a multiple of the order modulo `p ^ 2`
  have hB2 : p * (p - 1) ∣ orderOf (m : ZMod (p ^ j)) := by
    rw [← hord]
    have hdvd : p ^ 2 ∣ p ^ j := pow_dvd_pow p hj
    have h := orderOf_map_dvd (ZMod.castHom hdvd (ZMod (p ^ 2))).toMonoidHom (m : ZMod (p ^ j))
    simpa using h
  -- `m ^ (p ^ (j - 2) * (p - 1)) ≠ 1` modulo `p ^ j`
  have hB3 : ¬ (m : ZMod (p ^ j)) ^ (p ^ (j - 2) * (p - 1)) = 1 := by
    intro h
    have hx1 : 1 ≤ m ^ (p - 1) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hm0)
    have hpx : p ∣ m ^ (p - 1) - 1 := by
      have h := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime hp] at h
      exact (Nat.modEq_iff_dvd' hx1).mp h.symm
    have hpx2 : ¬ p ^ 2 ∣ m ^ (p - 1) - 1 := by
      intro hd
      have h1 : (m : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
        have h2 : m ^ (p - 1) ≡ 1 [MOD p ^ 2] := ((Nat.modEq_iff_dvd' hx1).mpr hd).symm
        have h3 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h2
        push_cast at h3
        exact h3
      have h4 := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at h4
      have h5 := Nat.le_of_dvd (by omega) h4
      have h6 : p * (p - 1) = (p - 1) + (p - 1) * (p - 1) := by
        rcases Nat.exists_eq_add_of_le (show 1 ≤ p by omega) with ⟨r, rfl⟩
        simp; ring
      have h7 : 0 < (p - 1) * (p - 1) := Nat.mul_pos (by omega) (by omega)
      omega
    have hx2 : 1 < m ^ (p - 1) := by
      by_contra hc
      have he : m ^ (p - 1) = 1 := by omega
      rw [he] at hpx2
      simp at hpx2
    have hdiv : p ^ j ∣ (m ^ (p - 1)) ^ (p ^ (j - 2)) - 1 := by
      have h1 : (m ^ (p - 1)) ^ (p ^ (j - 2)) ≡ 1 [MOD p ^ j] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [← pow_mul, mul_comm]
        exact h
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp h1.symm
    have hnd : ¬ p ∣ m ^ (p - 1) := by
      intro hd
      have h1 : p ∣ m ^ (p - 1) - (m ^ (p - 1) - 1) := Nat.dvd_sub hd hpx
      rw [Nat.sub_sub_self hx1] at h1
      exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
    have hv := padicValNat.pow_sub_pow (p := p) (hp.odd_of_ne_two hp2) hx2 (by simpa using hpx) hnd
      (n := p ^ (j - 2)) (by positivity)
    have hv1 : padicValNat p (m ^ (p - 1) - 1) = 1 := by
      have hne : m ^ (p - 1) - 1 ≠ 0 := by omega
      have h1 : 1 ≤ padicValNat p (m ^ (p - 1) - 1) := (padicValNat_dvd_iff_le hne).mp (by simpa using hpx)
      have h2 : ¬ 2 ≤ padicValNat p (m ^ (p - 1) - 1) := fun h2 => hpx2 ((padicValNat_dvd_iff_le hne).mpr h2)
      omega
    rw [one_pow, hv1, padicValNat.prime_pow] at hv
    have hne : (m ^ (p - 1)) ^ (p ^ (j - 2)) - 1 ≠ 0 := by
      have : 1 < (m ^ (p - 1)) ^ (p ^ (j - 2)) := Nat.one_lt_pow (by positivity) hx2
      omega
    have h1 := (padicValNat_dvd_iff_le hne).mp hdiv
    omega
  -- `d = (p - 1) * p ^ i` with `i ≤ j - 1`
  obtain ⟨e, he⟩ : (p - 1) ∣ orderOf (m : ZMod (p ^ j)) := (Dvd.intro_left p rfl).trans hB2
  have hp1 : 0 < p - 1 := by omega
  have he_dvd : e ∣ p ^ (j - 1) := by
    rw [he, mul_comm (p ^ (j - 1))] at hB1
    exact Nat.dvd_of_mul_dvd_mul_left hp1 hB1
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp he_dvd
  by_cases hij : i = j - 1
  · rw [he, hij, mul_comm]
  · exfalso
    have hi2 : i ≤ j - 2 := by omega
    apply hB3
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [he, mul_comm]
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p hi2) _
