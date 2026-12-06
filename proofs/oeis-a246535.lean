import OMAStatements.S_oeis_a246535
import Mathlib

/-!
If `m < b ^ n` then `m` has at most `n` digits in base `b`, so at most `n` distinct ones: only the
bases with `b ^ n ≤ m` matter. For `2610787117` these are the bases from `2` to `37`
(`38 ^ 6` is larger), and for each of them the digit list is written out and checked by
recomputing the number from it. In base `8` the next number has seven distinct digits.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a246535.main := by
  have key : ∀ (b : ℕ) (L : List ℕ) (m : ℕ), 1 < b → (∀ l ∈ L, l < b) →
      (∀ h : L ≠ [], L.getLast h ≠ 0) → Nat.ofDigits b L = m →
      OMA.S_oeis_a246535.distinct b m = L.toFinset.card := by
    intro b L m hb h1 h2 h3
    unfold OMA.S_oeis_a246535.distinct
    rw [← h3, Nat.digits_ofDigits b hb L h1 h2]
  have part1 : ∀ n m : ℕ, 0 < n →
      (OMA.S_oeis_a246535.Good n m ↔ ∀ b : ℕ, 2 ≤ b → b ^ n ≤ m → OMA.S_oeis_a246535.distinct b m ≤ n) := by
    intro n m _
    constructor
    · intro h b hb _
      exact h b hb
    · intro h b hb
      by_cases hbm : b ^ n ≤ m
      · exact h b hb hbm
      · have hlen : (Nat.digits b m).length ≤ n :=
          (Nat.digits_length_le_iff (by omega) m).mpr (by omega)
        exact le_trans (List.toFinset_card_le _) hlen
  have h2 : OMA.S_oeis_a246535.distinct 2 2610787117 ≤ 6 := by
    rw [key 2 [1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h3 : OMA.S_oeis_a246535.distinct 3 2610787117 ≤ 6 := by
    rw [key 3 [1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 2, 1, 1, 2, 2, 1, 0, 2, 0, 2] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h4 : OMA.S_oeis_a246535.distinct 4 2610787117 ≤ 6 := by
    rw [key 4 [1, 3, 2, 0, 3, 0, 3, 1, 1, 3, 1, 2, 3, 2, 1, 2] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h5 : OMA.S_oeis_a246535.distinct 5 2610787117 ≤ 6 := by
    rw [key 5 [2, 3, 4, 1, 4, 1, 0, 3, 3, 1, 2, 3, 0, 2] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h6 : OMA.S_oeis_a246535.distinct 6 2610787117 ≤ 6 := by
    rw [key 6 [1, 2, 2, 1, 2, 1, 2, 2, 0, 1, 1, 1, 1] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h7 : OMA.S_oeis_a246535.distinct 7 2610787117 ≤ 6 := by
    rw [key 7 [1, 5, 1, 6, 1, 2, 1, 6, 4, 1, 2, 1] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h8 : OMA.S_oeis_a246535.distinct 8 2610787117 ≤ 6 := by
    rw [key 8 [5, 5, 4, 1, 7, 2, 7, 4, 3, 3, 2] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h9 : OMA.S_oeis_a246535.distinct 9 2610787117 ≤ 6 := by
    rw [key 9 [4, 6, 5, 1, 8, 5, 7, 5, 6, 6] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h10 : OMA.S_oeis_a246535.distinct 10 2610787117 ≤ 6 := by
    rw [key 10 [7, 1, 1, 7, 8, 7, 0, 1, 6, 2] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h11 : OMA.S_oeis_a246535.distinct 11 2610787117 ≤ 6 := by
    rw [key 11 [4, 0, 0, 3, 10, 7, 10, 1, 1, 1] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h12 : OMA.S_oeis_a246535.distinct 12 2610787117 ≤ 6 := by
    rw [key 12 [1, 1, 2, 0, 2, 4, 10, 0, 6] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h13 : OMA.S_oeis_a246535.distinct 13 2610787117 ≤ 6 := by
    rw [key 13 [3, 6, 11, 11, 7, 11, 7, 2, 3] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h14 : OMA.S_oeis_a246535.distinct 14 2610787117 ≤ 6 := by
    rw [key 14 [1, 6, 0, 13, 4, 10, 10, 10, 1] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h15 : OMA.S_oeis_a246535.distinct 15 2610787117 ≤ 6 := by
    rw [key 15 [7, 4, 8, 1, 1, 3, 4, 0, 1] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h16 : OMA.S_oeis_a246535.distinct 16 2610787117 ≤ 6 := by
    rw [key 16 [13, 2, 3, 7, 13, 9, 11, 9] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h17 : OMA.S_oeis_a246535.distinct 17 2610787117 ≤ 6 := by
    rw [key 17 [13, 7, 14, 0, 13, 2, 6, 6] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h18 : OMA.S_oeis_a246535.distinct 18 2610787117 ≤ 6 := by
    rw [key 18 [13, 16, 14, 5, 12, 13, 4, 4] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h19 : OMA.S_oeis_a246535.distinct 19 2610787117 ≤ 6 := by
    rw [key 19 [5, 5, 13, 9, 7, 9, 17, 2] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h20 : OMA.S_oeis_a246535.distinct 20 2610787117 ≤ 6 := by
    rw [key 20 [17, 15, 7, 8, 17, 15, 0, 2] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h21 : OMA.S_oeis_a246535.distinct 21 2610787117 ≤ 6 := by
    rw [key 21 [1, 4, 0, 8, 5, 9, 9, 1] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h22 : OMA.S_oeis_a246535.distinct 22 2610787117 ≤ 6 := by
    rw [key 22 [15, 5, 8, 0, 13, 0, 1, 1] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h23 : OMA.S_oeis_a246535.distinct 23 2610787117 ≤ 6 := by
    rw [key 23 [8, 8, 8, 12, 14, 14, 17] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h24 : OMA.S_oeis_a246535.distinct 24 2610787117 ≤ 6 := by
    rw [key 24 [13, 12, 0, 3, 21, 15, 13] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h25 : OMA.S_oeis_a246535.distinct 25 2610787117 ≤ 6 := by
    rw [key 25 [17, 9, 9, 15, 8, 17, 10] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h26 : OMA.S_oeis_a246535.distinct 26 2610787117 ≤ 6 := by
    rw [key 26 [3, 3, 19, 4, 19, 11, 8] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h27 : OMA.S_oeis_a246535.distinct 27 2610787117 ≤ 6 := by
    rw [key 27 [4, 17, 19, 17, 25, 19, 6] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h28 : OMA.S_oeis_a246535.distinct 28 2610787117 ≤ 6 := by
    rw [key 28 [1, 17, 17, 15, 19, 11, 5] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h29 : OMA.S_oeis_a246535.distinct 29 2610787117 ≤ 6 := by
    rw [key 29 [28, 5, 21, 8, 8, 11, 4] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h30 : OMA.S_oeis_a246535.distinct 30 2610787117 ≤ 6 := by
    rw [key 30 [7, 17, 24, 5, 13, 17, 3] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h31 : OMA.S_oeis_a246535.distinct 31 2610787117 ≤ 6 := by
    rw [key 31 [8, 30, 23, 30, 5, 29, 2] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h32 : OMA.S_oeis_a246535.distinct 32 2610787117 ≤ 6 := by
    rw [key 32 [13, 25, 28, 26, 25, 13, 2] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h33 : OMA.S_oeis_a246535.distinct 33 2610787117 ≤ 6 := by
    rw [key 33 [4, 0, 0, 16, 23, 0, 2] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h34 : OMA.S_oeis_a246535.distinct 34 2610787117 ≤ 6 := by
    rw [key 34 [13, 12, 16, 23, 15, 23, 1] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h35 : OMA.S_oeis_a246535.distinct 35 2610787117 ≤ 6 := by
    rw [key 35 [22, 27, 34, 27, 24, 14, 1] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h36 : OMA.S_oeis_a246535.distinct 36 2610787117 ≤ 6 := by
    rw [key 36 [13, 8, 8, 14, 6, 7, 1] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  have h37 : OMA.S_oeis_a246535.distinct 37 2610787117 ≤ 6 := by
    rw [key 37 [36, 1, 22, 1, 24, 0, 1] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  refine ⟨part1, ?_, ?_, ?_, ?_⟩
  · refine (part1 6 2610787117 (by norm_num)).mpr ?_
    intro b hb hbm
    have hb37 : b ≤ 37 := by
      by_contra hcon
      have h38 : 38 ^ 6 ≤ b ^ 6 := Nat.pow_le_pow_left (by omega) 6
      omega
    interval_cases b <;> assumption
  · intro h
    have h8 := h 8 (by norm_num)
    rw [key 8 [6, 5, 4, 1, 7, 2, 7, 4, 3, 3, 2] 2610787118 (by decide) (by decide) (by decide) (by decide)] at h8
    revert h8
    decide
  · rw [key 7 [1, 5, 1, 6, 1, 2, 1, 6, 4, 1, 2, 1] 2610787117 (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [key 37 [0, 2, 22, 1, 24, 0, 1] 2610787118 (by decide) (by decide) (by decide) (by decide)]
    decide
