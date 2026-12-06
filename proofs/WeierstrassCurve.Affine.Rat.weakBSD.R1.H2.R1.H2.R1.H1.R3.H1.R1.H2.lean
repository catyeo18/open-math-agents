import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3_H1_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R3.H1.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R3.H1.R1
-- Credit: @Andolini001

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3_H1_R1.H2 := by
  intro M d hM p hp hpM
  rcases hpM with ⟨k, hk⟩
  have hp3M3 : (p : ℤ) ^ 3 ∣ (M : ℤ) ^ 3 := by
    refine ⟨(k : ℤ) ^ 3, ?_⟩
    norm_num [hk]
    ring
  have hp3 : (p : ℤ) ^ 3 ∣ 1 - d := dvd_trans hp3M3 hM
  have hp_dvd_p3 : (p : ℤ) ∣ (p : ℤ) ^ 3 := by
    refine ⟨(p : ℤ) ^ 2, by ring⟩
  have hp_not_dvd_one : ¬ (p : ℤ) ∣ (1 : ℤ) := by
    intro h
    have hnat : p ∣ 1 := by exact_mod_cast h
    exact hp.not_dvd_one hnat
  constructor
  · intro hpd
    have h1 : (p : ℤ) ∣ 1 - d := dvd_trans hp_dvd_p3 hp3
    have h2 : (p : ℤ) ∣ (1 - d) + d := dvd_add h1 hpd
    exact hp_not_dvd_one (by simpa using h2)
  · refine ⟨1, ?_⟩
    simpa using hp3
