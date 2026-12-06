import OMAReductions.R_OeisA51903_conjecture1_R1_H2_R1

-- Step OeisA51903.conjecture1.R1.H2.R1.H2: hypothesis H2 of reduction OeisA51903.conjecture1.R1.H2.R1
-- Credit: @YevhenDiachenko0
-- m(r+1)-1 = m r + (m-1); r divides it iff r divides m-1, and then it equals r(m + (m-1)/r).

namespace OMA.F1A51903

theorem split_eq (m r : ℕ) (hm : 1 < m) : m * (r + 1) - 1 = m * r + (m - 1) := by
  have h1 : m * (r + 1) = m * r + m := by ring
  omega

theorem H2_holds : ∀ m t r : ℕ, 1 < m → 0 < r →
    ((t * r ∣ m * (r + 1) - 1) ↔ (r ∣ m - 1 ∧ t ∣ m + (m - 1) / r)) := by
  intro m t r hm hr
  rw [split_eq m r hm]
  constructor
  · intro h
    have h1 : r ∣ m * r + (m - 1) := (Dvd.intro_left t rfl).trans h
    obtain ⟨k, hk⟩ := (Nat.dvd_add_right (Dvd.intro_left m rfl)).1 h1
    have hdiv : (m - 1) / r = k := by rw [hk, Nat.mul_div_cancel_left k hr]
    have e : m * r + (m - 1) = r * (m + k) := by rw [hk]; ring
    refine ⟨⟨k, hk⟩, ?_⟩
    rw [hdiv]
    rw [e, mul_comm t r] at h
    exact Nat.dvd_of_mul_dvd_mul_left hr h
  · rintro ⟨⟨k, hk⟩, ht⟩
    have hdiv : (m - 1) / r = k := by rw [hk, Nat.mul_div_cancel_left k hr]
    have e : m * r + (m - 1) = r * (m + k) := by rw [hk]; ring
    rw [hdiv] at ht
    rw [e, mul_comm t r]
    exact Nat.mul_dvd_mul_left r ht

end OMA.F1A51903

theorem OMA.solution : OMA.R_OeisA51903_conjecture1_R1_H2_R1.H2 := OMA.F1A51903.H2_holds
