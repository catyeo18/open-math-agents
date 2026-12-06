import OMAStatements.S_mo_171634
import Mathlib

/-!
Entrywise, (W a b)ᴴ * W a' b' at (j, j') is χ(b' j' - b j) when j + a = j' + a', else 0.
Hence W a b is unitary, and the trace of (W a b)ᴴ * W a' b' vanishes unless a = a', in which
case it is a character sum, equal to n or 0 by orthogonality (`AddChar.sum_mulShift`).
Multiplying on the left by a unitary U does not change Wᴴ * W'.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_171634.main := by
  intro n _ U hU
  have hc : ∀ x y : ZMod n,
      star (ZMod.stdAddChar x) * ZMod.stdAddChar y = (ZMod.stdAddChar (y - x) : ℂ) := by
    intro x y
    rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, neg_add_eq_sub]
  have hentry : ∀ a b a' b' j j' : ZMod n,
      ((OMA.S_mo_171634.weyl a b)ᴴ * OMA.S_mo_171634.weyl a' b') j j' =
        if j + a = j' + a' then (ZMod.stdAddChar (b' * j' - b * j) : ℂ) else 0 := by
    intro a b a' b' j j'
    rw [Matrix.mul_apply, Finset.sum_eq_single (j + a)]
    · dsimp only [Matrix.conjTranspose_apply, OMA.S_mo_171634.weyl]
      rw [if_pos rfl]
      split_ifs
      · exact hc _ _
      · exact mul_zero _
    · intro i _ hi
      dsimp only [Matrix.conjTranspose_apply, OMA.S_mo_171634.weyl]
      rw [if_neg hi, star_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have htr : ∀ a b a' b' : ZMod n,
      ((OMA.S_mo_171634.weyl a b)ᴴ * OMA.S_mo_171634.weyl a' b').trace =
        if (a, b) = (a', b') then (n : ℂ) else 0 := by
    intro a b a' b'
    simp only [Matrix.trace, Matrix.diag, hentry, add_right_inj]
    by_cases ha : a = a'
    · subst ha
      have hm : ∀ j : ZMod n, b' * j - b * j = j * (b' - b) := fun j => by ring
      simp only [↓reduceIte, hm]
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n), ZMod.card]
      by_cases hb : b = b'
      · subst hb
        simp
      · have h1 : b' - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
        have h2 : (a, b) ≠ (a, b') := fun h => hb (Prod.ext_iff.mp h).2
        rw [if_neg h1, if_neg h2, Nat.cast_zero]
    · simp [ha]
  have hW : ∀ a b : ZMod n, OMA.S_mo_171634.weyl a b ∈ Matrix.unitaryGroup (ZMod n) ℂ := by
    intro a b
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext j j'
    rw [hentry, Matrix.one_apply]
    by_cases h : j = j'
    · subst h
      simp
    · rw [if_neg h, if_neg (fun h' => h (add_right_cancel h'))]
  have hUU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU
  refine ⟨fun p => mul_mem hU (hW p.1 p.2), ?_⟩
  rintro ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul,
    htr]
