import OMAReductions.R_oeis_a230667_R1_H2_R1

open OMA.S_oeis_a230667

private theorem orders_of_two :
    orderOf (2 : ZMod 9) = 6 ∧ orderOf (2 : ZMod 25) = 20 ∧
      orderOf (2 : ZMod 7) = 3 ∧ orderOf (2 : ZMod 11) = 10 ∧
      orderOf (2 : ZMod 13) = 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    refine (orderOf_eq_iff (by decide)).2 ⟨by decide, ?_⟩ <;>
    intro e he hpos <;> interval_cases e <;> decide

-- The divisor d certifies compositeness, while q is the modulus for the order test.
private theorem good_order_dvd {n q d : ℕ} (hg : Good n) (hq : q ∣ n)
    (hd : d ∣ q) (hd₁ : 1 < d) (hdn : d < n) : orderOf (2 : ZMod q) ∣ n - 1 := by
  have hnotprime : ¬ n.Prime := by
    intro hp
    have heq := (hp.dvd_iff_eq (ne_of_gt hd₁)).mp (hd.trans hq)
    omega
  obtain ⟨hn, hpow⟩ := hg.resolve_left hnotprime
  have hcongr : 2 ^ (n - 1) ≡ 1 [MOD n] := by
    change 2 ^ (n - 1) % n = 1 % n
    rw [hpow, Nat.mod_eq_of_lt hn]
  apply orderOf_dvd_of_pow_eq_one
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hcongr.of_dvd hq)

theorem OMA.solution : OMA.R_oeis_a230667_R1_H2_R1.H1 := by
  intro m hm _ ⟨i, hi, hbad⟩ hall
  have hg := hall i hi
  generalize hn : m + 2 * i = n at hg hbad
  have hlarge : 17 ≤ n := by omega
  obtain ⟨orderNine, orderTwentyFive, orderSeven, orderEleven, orderThirteen⟩ := orders_of_two
  rcases hbad with h9 | h25 | ⟨h7, h3⟩ | ⟨h11, h10⟩ | ⟨h13, h12⟩
  · have h := good_order_dvd hg h9 (dvd_refl _) (by decide) (by omega)
    rw [orderNine] at h
    omega
  · have h := good_order_dvd hg h25 (by decide : 5 ∣ 25) (by decide) (by omega)
    rw [orderTwentyFive] at h
    omega
  · apply h3
    simpa only [orderSeven] using good_order_dvd hg h7 (dvd_refl _) (by decide) (by omega)
  · apply h10
    simpa only [orderEleven] using good_order_dvd hg h11 (dvd_refl _) (by decide) (by omega)
  · apply h12
    simpa only [orderThirteen] using good_order_dvd hg h13 (dvd_refl _) (by decide) (by omega)
