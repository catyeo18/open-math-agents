import OMAStatements.S_mo_232174
import Mathlib

/-!
The finite claims are checked by kernel computation. `coord` has inverse
`(a, b) ↦ (2a + b, a + b)`. For the divided operators with large `i`, the shifted
vector is not a root (the roots of second coordinate 1 have first coordinate in
`[0, 3]`, the only root of second coordinate -2 is `(-3, -2)`), so both sides vanish.
-/

theorem OMA.solution : type_of% @OMA.S_mo_232174.main := by
  have hR : OMA.S_mo_232174.roots = {(1,0),(0,1),(1,1),(2,1),(3,1),(3,2),
      (-1,0),(0,-1),(-1,-1),(-2,-1),(-3,-1),(-3,-2)} := by decide +kernel
  have hroots : ∀ a b : ℤ, (a, b) ∈ OMA.S_mo_232174.roots →
      (b = 1 → 0 ≤ a ∧ a ≤ 3) ∧ (b = -2 → a = -3) := by
    intro a b h
    rw [hR] at h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    refine ⟨fun hb => ?_, fun hb => ?_⟩ <;> omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    simp only [OMA.S_mo_232174.coord, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact Prod.ext (by omega) (by omega)
  · intro p
    refine ⟨(2 * p.1 + p.2, p.1 + p.2), ?_⟩
    simp only [OMA.S_mo_232174.coord]
    exact Prod.ext (by ring) (by ring)
  · intro v
    simp only [OMA.S_mo_232174.pairing, OMA.S_mo_232174.coord]
    ring
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j <;> decide +kernel
  · decide +kernel
  · intro j i
    have hj := j.isLt
    rcases Nat.lt_or_ge i 4 with hi | hi
    · interval_cases i <;> fin_cases j <;> decide +kernel
    · constructor
      · simp only [OMA.S_mo_232174.dualCoeff]
        rw [if_neg (fun h => by have := (hroots _ _ h).1 rfl; omega),
          Nat.choose_eq_zero_of_lt (by omega)]
      · simp only [OMA.S_mo_232174.dualCoeff]
        rw [if_neg (fun h => by have := (hroots _ _ h).1 rfl; omega),
          Nat.choose_eq_zero_of_lt (by omega)]
  · intro i hi
    constructor
    · simp only [OMA.S_mo_232174.dualCoeff]
      rw [if_neg (fun h => by have := (hroots _ _ h).2 rfl; omega)]
    · simp only [OMA.S_mo_232174.dualCoeff]
      rw [if_neg (fun h => by have := (hroots _ _ h).2 rfl; omega)]
