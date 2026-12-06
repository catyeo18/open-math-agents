import OMAReductions.R_Erdos376_erdos_376_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos376_erdos_376_R2.H3 := by
  unfold OMA.R_Erdos376_erdos_376_R2.H3
  rintro ⟨S, hS, h⟩
  apply hS.mono
  intro n hn
  obtain ⟨h3, h5, h7⟩ := h n hn
  have c3 : Nat.Coprime n.centralBinom 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
  have c5 : Nat.Coprime n.centralBinom 5 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5).symm
  have c7 : Nat.Coprime n.centralBinom 7 :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 7)).mpr h7).symm
  have e : (105 : ℕ) = 3 * 5 * 7 := by norm_num
  show Nat.Coprime n.centralBinom 105
  rw [e]
  first
    | exact (c3.mul_right c5).mul_right c7
    | exact Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr ⟨c3, c5⟩, c7⟩
