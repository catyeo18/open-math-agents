import OMAStatements.S_mo_246949
import Mathlib

/-!
Entrywise. (1) the new entry of row i is M i l + a * M j l, whose second term has degree
(p i + p j) + (p j + q l + d) = p i + q l + d in ZMod 2. (2) the row j is unchanged since i ≠ j,
so the two additions cancel. (3) compare the entry (i, j) for one direction; for the other,
each entry of 1 + single i j a is a sum of 1 or 0 and a or 0, all of degree p k + p l.
-/

theorem OMA.solution : type_of% @OMA.S_mo_246949.main := by
  intro R I J _ _ A _ p q d i j a
  have key : ∀ x y z w : ZMod 2, x + y + (y + z + w) = x + z + w := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro ha M hM k l
    show (if k = i then M k l + a * M j l else M k l) ∈ A (p k + q l + d)
    by_cases hk : k = i
    · rw [if_pos hk]
      subst hk
      have h2 := SetLike.mul_mem_graded ha (hM j l)
      rw [key] at h2
      exact (A _).add_mem (hM k l) h2
    · rw [if_neg hk]
      exact hM k l
  · intro hij M
    ext k l
    show (if k = i then (if k = i then M k l + a * M j l else M k l) +
        -a * (if j = i then M j l + a * M j l else M j l)
      else (if k = i then M k l + a * M j l else M k l)) = M k l
    by_cases hk : k = i
    · rw [if_pos hk, if_pos hk, if_neg (Ne.symm hij)]
      rw [neg_mul, add_neg_cancel_right]
    · rw [if_neg hk, if_neg hk]
  · intro hij
    constructor
    · intro h
      have h1 := h i j
      rw [Matrix.add_apply, Matrix.one_apply_ne hij, Matrix.single_apply_same, zero_add,
        add_zero] at h1
      exact h1
    · intro ha k l
      rw [add_zero, Matrix.add_apply]
      refine (A _).add_mem ?_ ?_
      · by_cases hkl : k = l
        · subst hkl
          rw [Matrix.one_apply_eq, CharTwo.add_self_eq_zero]
          exact SetLike.one_mem_graded A
        · rw [Matrix.one_apply_ne hkl]
          exact (A _).zero_mem
      · by_cases h : i = k ∧ j = l
        · obtain ⟨rfl, rfl⟩ := h
          rw [Matrix.single_apply_same]
          exact ha
        · rw [Matrix.single_apply_of_ne i j a k l h]
          exact (A _).zero_mem
