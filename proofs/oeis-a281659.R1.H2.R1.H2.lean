import OMAReductions.R_oeis_a281659_R1_H2_R1

-- Credit: @retiredrats
open OMA.S_oeis_a281659

theorem OMA.solution : OMA.R_oeis_a281659_R1_H2_R1.H2 := by
  intro n
  let S : Set (ℕ × ℕ × ℕ × ℕ) := {t | P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  have fin : S.Finite := by
    refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
      ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset ?_
    rintro ⟨x,y,z,w⟩ h
    change P n x y z w at h
    have eqn := h.2
    change x^2+y^2+z^2+w^2=n at eqn
    change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
    have b (v : ℕ) : v ≤ v^2 := by simpa [pow_two] using Nat.le_mul_self v
    exact ⟨by have := b x; omega, by have := b y; omega,
      by have := b z; omega, by have := b w; omega⟩
  change 0 < S.ncard ↔ _
  rw [Set.ncard_pos fin]
  constructor
  · rintro ⟨⟨x,y,z,w⟩,h⟩
    exact ⟨x,y,z,w,h⟩
  · rintro ⟨x,y,z,w,h⟩
    exact ⟨(x,y,z,w),h⟩
