import OMAStatements.S_mo_334657
import Mathlib

open Polynomial OMA.S_mo_334657

theorem OMA.solution : type_of% @OMA.S_mo_334657.main := by
  have hd : ∀ c : ℂ, (derivative P).eval c = 4 * (c^5 - c)^3 * (5 * c^4 - 1) := by
    intro c
    simp [P, derivative_pow, derivative_sub, derivative_X_pow]
    try ring
  have he : ∀ c : ℂ, P.eval c = (c^5 - c)^4 := by
    intro c; simp [P]
  refine ⟨?_, ?_⟩
  · ext v
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hd, he]
    constructor
    · rintro ⟨c, h1, rfl⟩
      rcases mul_eq_zero.mp h1 with h2 | h2
      · left
        have : c^5 - c = 0 := by
          rcases mul_eq_zero.mp h2 with h3 | h3
          · norm_num at h3
          · exact pow_eq_zero_iff (by norm_num) |>.mp h3
        rw [this]; norm_num
      · right
        have h4 : c^4 = 1/5 := by linear_combination h2 / 5
        have : (c^5 - c)^4 = c^4 * (c^4 - 1)^4 := by ring
        rw [this, h4]; norm_num
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num, by norm_num⟩
      · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (1/5 : ℂ) (by norm_num : 0 < 4)
        refine ⟨c, ?_, ?_⟩
        · rw [hc]; norm_num
        · have : (c^5 - c)^4 = c^4 * (c^4 - 1)^4 := by ring
          rw [this, hc]; norm_num
  · intro x hx
    rw [he]
    have : x^5 - x = 1 := by linear_combination hx
    rw [this]; norm_num
