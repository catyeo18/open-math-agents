import OMAReductions.R_Erdos1210_erdos_1210_R1_H2_R1

open Finset

theorem OMA.solution :
    OMA.R_Erdos1210_erdos_1210_R1_H2_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C, fun n B hB hcop => ?_⟩
  set S : Finset ℕ := (Finset.range n).filter Nat.Prime
  set P : ℕ := ∏ b ∈ B, b
  set Q : ℕ := ∏ p ∈ S, p
  have hPpos : 0 < P := Finset.prod_pos (fun b hb => by have := (hB b hb).1; omega)
  have hQpos : 0 < Q := Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have hnat : Q * (∑ b ∈ B, P / b) ≤ P * (∑ p ∈ S, Q / p) + C * P * Q :=
    hC n B hB hcop
  have hPQ_pos : (0 : ℚ) < (P : ℚ) * (Q : ℚ) := by positivity
  have hsumB : (P : ℚ) * (∑ b ∈ B, (1 : ℚ) / (b : ℚ)) = ((∑ b ∈ B, P / b : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hb_pos : 0 < b := by have := (hB b hb).1; omega
    have hdvd : b ∣ P := Finset.dvd_prod_of_mem _ hb
    have hmul : (P / b : ℕ) * b = P := Nat.div_mul_cancel hdvd
    have hmulQ : ((P / b : ℕ) : ℚ) * (b : ℚ) = (P : ℚ) := by exact_mod_cast hmul
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb_pos.ne'
    field_simp [hbQ]
    linarith
  have hsumS : (Q : ℚ) * (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) = ((∑ p ∈ S, Q / p : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
    have hdvd : p ∣ Q := Finset.dvd_prod_of_mem _ hp
    have hmul : (Q / p : ℕ) * p = Q := Nat.div_mul_cancel hdvd
    have hmulQ : ((Q / p : ℕ) : ℚ) * (p : ℚ) = (Q : ℚ) := by exact_mod_cast hmul
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    field_simp [hpQ]
    linarith
  have hnatQ : (Q : ℚ) * ((∑ b ∈ B, P / b : ℕ) : ℚ) ≤
      (P : ℚ) * ((∑ p ∈ S, Q / p : ℕ) : ℚ) + (C : ℚ) * (P : ℚ) * (Q : ℚ) := by
    exact_mod_cast hnat
  have hineq : ((P : ℚ) * (Q : ℚ)) * (∑ b ∈ B, (1 : ℚ) / (b : ℚ)) ≤
      ((P : ℚ) * (Q : ℚ)) * ((∑ p ∈ S, (1 : ℚ) / (p : ℚ)) + (C : ℚ)) := by
    calc ((P : ℚ) * (Q : ℚ)) * (∑ b ∈ B, (1 : ℚ) / (b : ℚ))
        = (Q : ℚ) * ((P : ℚ) * (∑ b ∈ B, (1 : ℚ) / (b : ℚ))) := by ring
      _ = (Q : ℚ) * ((∑ b ∈ B, P / b : ℕ) : ℚ) := by rw [hsumB]
      _ ≤ (P : ℚ) * ((∑ p ∈ S, Q / p : ℕ) : ℚ) + (C : ℚ) * (P : ℚ) * (Q : ℚ) := hnatQ
      _ = (P : ℚ) * ((Q : ℚ) * (∑ p ∈ S, (1 : ℚ) / (p : ℚ))) + (C : ℚ) * (P : ℚ) * (Q : ℚ) := by
          rw [hsumS]
      _ = ((P : ℚ) * (Q : ℚ)) * ((∑ p ∈ S, (1 : ℚ) / (p : ℚ)) + (C : ℚ)) := by ring
  exact le_of_mul_le_mul_left hineq hPQ_pos
