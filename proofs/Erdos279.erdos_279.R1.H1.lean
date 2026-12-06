import OMAReductions.R_Erdos279_erdos_279_R1

theorem OMA.solution :
    OMA.R_Erdos279_erdos_279_R1.H1 := by
  intro hcore k hk
  obtain ⟨b, N, hN⟩ := hcore k hk
  refine ⟨fun p => b p % p, N, fun p hp => Nat.mod_lt (b p) hp.pos, fun n hn => ?_⟩
  obtain ⟨p, hp, hkp, hmod⟩ := hN n hn
  refine ⟨p, n / p, (Nat.le_div_iff_mul_le hp.pos).mpr hkp, hp, ?_⟩
  have hdiv := Nat.div_add_mod n p
  rw [hmod] at hdiv
  dsimp only
  rw [Nat.mul_comm (n / p) p]
  omega
