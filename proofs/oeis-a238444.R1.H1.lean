import OMAReductions.R_oeis_a238444_R1

-- Credit: @DTitovAI

/-!
A factorial and its complementary quotient multiply to minus one modulo
the prime. Their sum vanishes exactly when the factorial is one or minus
one. Wilson's theorem also identifies both endpoints of the interval.
-/

open OMA.S_oeis_a238444

private theorem factorial_test (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i ≤ p - 1) :
    (p ∣ i.factorial + (p - 1).factorial / i.factorial) ↔
      ((i.factorial : ZMod p) = 1 ∨ (i.factorial : ZMod p) = -1) := by
  let x : ZMod p := i.factorial
  let y : ZMod p := ((p - 1).factorial / i.factorial : ℕ)
  have hmul : x * y = -1 := by
    change (i.factorial : ZMod p) * ↑((p - 1).factorial / i.factorial) = -1
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hi)]
    exact ZMod.wilsons_lemma p
  have hx : x ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hmul
    exact (neg_ne_zero.mpr one_ne_zero) hmul.symm
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ← mul_self_eq_one_iff]
  change (x + y = 0) ↔ x * x = 1
  constructor
  · intro hsum
    linear_combination x * hsum - hmul
  · intro hsquare
    have hzero : x * (x + y) = 0 := by linear_combination hsquare + hmul
    exact (mul_eq_zero.mp hzero).resolve_left hx

theorem OMA.solution : OMA.R_oeis_a238444_R1.H1 := by
  intro p hp hp5
  let _ : Fact p.Prime := ⟨hp⟩
  let middle := (Finset.Icc 2 (p - 3)).filter
    (fun i => (i.factorial : ZMod p) = 1 ∨ (i.factorial : ZMod p) = -1)
  have hlast : (((p - 2).factorial : ℕ) : ZMod p) = 1 := by
    have hpred : p - 1 = (p - 2) + 1 := by omega
    have hmod : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one, zero_sub]
    have h := ZMod.wilsons_lemma p
    rw [hpred, Nat.factorial_succ, Nat.cast_mul, ← hpred, hmod, neg_one_mul] at h
    exact neg_injective h
  have hset :
      (Finset.Icc 1 (p - 2)).filter
        (fun i => p ∣ i.factorial + (p - 1).factorial / i.factorial) =
      insert 1 (insert (p - 2) middle) := by
    ext i
    simp only [middle, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hgood⟩
      by_cases hfirst : i = 1
      · exact Or.inl hfirst
      by_cases hend : i = p - 2
      · exact Or.inr (Or.inl hend)
      exact Or.inr (Or.inr ⟨⟨by omega, by omega⟩,
        (factorial_test p i (by omega)).mp hgood⟩)
    · rintro (rfl | rfl | ⟨⟨hlo, hhi⟩, hgood⟩)
      · exact ⟨⟨by omega, by omega⟩,
          (factorial_test p 1 (by omega)).mpr (Or.inl (by simp))⟩
      · exact ⟨⟨by omega, by omega⟩,
          (factorial_test p (p - 2) (by omega)).mpr (Or.inl hlast)⟩
      · exact ⟨⟨by omega, by omega⟩, (factorial_test p i (by omega)).mpr hgood⟩
  have hend : p - 2 ∉ middle := by
    intro h
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
    omega
  have hfirst : 1 ∉ insert (p - 2) middle := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
      omega
  change count p = 2 + middle.card
  unfold count
  rw [hset, Finset.card_insert_of_notMem hfirst, Finset.card_insert_of_notMem hend]
  omega
