import OMAStatements.S_oeis_a058347
import Mathlib

open OMA.S_oeis_a058347 in
theorem OMA.solution : type_of% @OMA.S_oeis_a058347.main := by
  let S (n k : ℕ) : ℚ := (T n k : ℚ) / (2 : ℚ) ^ (n * k)
  let q (n : ℕ) : ℚ := ((2 : ℚ) ^ n)⁻¹
  let F (n k : ℕ) : ℚ := 2 * (1 - q k) + 2 * ((k : ℚ) - 2) * q n + 4 * q n * q k + 2 * ((n : ℚ) - 1) * q k * (1 - q k)
  have qs (n : ℕ) : q (n + 1) = q n / 2 := by simp [q, pow_succ, div_eq_mul_inv, mul_comm]
  have zr (n : ℕ) : S 0 n = 0 := by simp [S, T]
  have zc (n : ℕ) : S n 0 = 0 := by rcases n with _ | _ | n <;> simp [S, T]
  have orow (n : ℕ) : S 1 n = n := by rcases n with _ | n <;> simp [S, T]
  have ocol (n : ℕ) : S n 1 = n := by
    have h1 (m : ℕ) : T m 1 = m * 2 ^ m := by
      induction m with | zero => rfl | succ m ih => cases m with | zero => rfl | succ m => rw [T, ih, pow_succ (2 : ℕ) (m + 1)]; ring
    simp [S, h1]
  have vert (n k : ℕ) : S (n + 1) (k + 1) = q (k + 1) * S n (k + 1) + (1 - q (k + 1)) * S n k + F (n + 1) (k + 1) := by
    cases n with
    | zero => simp [orow, zr, F, q]; ring
    | succ n =>
      cases k with
      | zero => simp [ocol, zc, F, q]; ring
      | succ k =>
        have h1 : 2 ≤ (2 : ℕ) ^ (k + 3) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : 1 ≤ (2 : ℕ) ^ (k + 2) := Nat.one_le_pow _ _ (by decide)
        simp only [S, q, F]; conv_lhs => rw [T]
        push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
        simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, pow_add, pow_mul]; field_simp <;> ring
  have horiz (n k : ℕ) : S (n + 1) (k + 1) = q (n + 1) * S (n + 1) k + (1 - q (n + 1)) * S n k + F (k + 1) (n + 1) := by
    induction n generalizing k with
    | zero => simp [orow, zr, F, q]; ring
    | succ n ih =>
      cases k with
      | zero => simp [ocol, zc, F, q]; ring
      | succ k =>
        rw [vert (n + 1) (k + 1), ih (k + 1), vert (n + 1) k]
        have a := vert n k; have b := ih k
        simp only [F, qs, Nat.cast_succ, Nat.cast_add, Nat.cast_one] at a b ⊢
        linear_combination -((1 - q n / 2) / 2) * a + ((1 - q k / 2) / 2) * b
  have symm (n k : ℕ) : S n k = S k n := by
    induction n generalizing k with
    | zero => rw [zr, zc]
    | succ n ih => cases k with | zero => rw [zc, zr] | succ k => rw [vert n k, horiz k n, ih (k + 1), ih k]
  intro n k; have h := symm n k; dsimp only [S] at h; rw [Nat.mul_comm k n] at h
  exact_mod_cast (div_left_inj' (by positivity : (2 : ℚ) ^ (n * k) ≠ 0)).1 h
