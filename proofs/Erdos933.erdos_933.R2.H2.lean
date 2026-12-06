import OMAReductions.R_Erdos933_erdos_933_R2
import Mathlib

/-! `2^a` dividing `n` or `n + 1` divides `n (n + 1)`, so `a ≤ k n`; likewise `b ≤ l n`;
hence `2^a 3^b ≤ 2^(k n) 3^(l n)`. -/

namespace Erdos933Step

lemma le_val (p a n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) (h : p ^ a ∣ n ∨ p ^ a ∣ n + 1) :
    a ≤ padicValNat p (n * (n + 1)) := by
  have hne : n * (n + 1) ≠ 0 := by positivity
  rw [← padicValNat_dvd_iff_le hne]
  rcases h with h | h
  · exact Dvd.dvd.mul_right h _
  · exact Dvd.dvd.mul_left h _

end Erdos933Step

open Filter in
theorem OMA.solution : OMA.R_Erdos933_erdos_933_R2.H2 := by
  intro h C
  have h1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  refine ((h C).and_eventually h1).mono fun n ⟨⟨a, b, ha, hb, hlt⟩, hn⟩ => ?_
  have hk := Erdos933Step.le_val 2 a n hn ha
  have hl := Erdos933Step.le_val 3 b n hn hb
  have hle : (2 : ℕ) ^ a * (3 : ℕ) ^ b ≤ (2 : ℕ) ^ Erdos933.k n * (3 : ℕ) ^ Erdos933.l n :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hk) (Nat.pow_le_pow_right (by norm_num) hl)
  have hle' : ((((2 : ℕ) ^ a * (3 : ℕ) ^ b : ℕ)) : ℝ) ≤
      (((2 : ℕ) ^ Erdos933.k n * (3 : ℕ) ^ Erdos933.l n : ℕ) : ℝ) := by exact_mod_cast hle
  exact lt_of_lt_of_le hlt hle'
