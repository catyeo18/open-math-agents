import OMAStatements.S_mo_99379
import Mathlib

/-!
Part 1: `(1)_k = k!` so the first factor is `1`; the second factor is `1`, `-1/2`, then `0`
(the factor `-1 + 1` appears), so the sum is `1` at `n = 0` and `1/2` afterwards.
Part 2: if `c_n` were hypergeometric, the ratio `c_{n+1} = c_n` for `n ≥ 1` gives
`(n + 1) ∏ (b_j + n) = w ∏ (a_i + n)` for all `n ≥ 1`, a polynomial identity with infinitely many
roots, hence true at `0`: `∏ b_j = w ∏ a_i`. But `c_1 / c_0 = 1/2` gives `w ∏ a_i = ∏ b_j / 2`
with `∏ b_j ≠ 0`, a contradiction.
-/

open OMA.S_mo_99379 in
theorem OMA.solution : type_of% @OMA.S_mo_99379.main := by
  have h0 : ∀ x : ℂ, risingFactorial x 0 = 1 := fun x => by simp [risingFactorial]
  have hrec : ∀ (x : ℂ) (k : ℕ), risingFactorial x (k + 1) = risingFactorial x k * (x + k) := by
    intro x k
    unfold risingFactorial
    rw [Fin.prod_univ_castSucc]
    simp
  have h1 : ∀ x : ℂ, risingFactorial x 1 = x := by
    intro x
    rw [hrec, h0]
    simp
  have hf : ∀ k : ℕ, risingFactorial 1 k = (k.factorial : ℂ) := by
    intro k
    induction k with
    | zero => rw [h0, Nat.factorial_zero, Nat.cast_one]
    | succ k ih =>
      rw [hrec, ih, Nat.factorial_succ]
      push_cast
      ring
  have hA : ∀ k, gaussianCoeff 1 1 1 1 k = 1 := by
    intro k
    have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    unfold gaussianCoeff
    rw [hf, one_pow, mul_one]
    exact div_self (mul_ne_zero hk hk)
  have hg0 : gaussianCoeff (-1) 1 2 1 0 = 1 := by
    unfold gaussianCoeff
    rw [h0, h0, h0]
    norm_num
  have hg1 : gaussianCoeff (-1) 1 2 1 1 = -(1 / 2) := by
    unfold gaussianCoeff
    rw [h1, h1, h1]
    norm_num
  have hz2 : ∀ i : ℕ, risingFactorial (-1) (i + 2) = 0 := by
    intro i
    induction i with
    | zero =>
      rw [show (0 : ℕ) + 2 = 1 + 1 from rfl, hrec, h1]
      norm_num
    | succ i ih =>
      rw [show i + 1 + 2 = (i + 2) + 1 by ring, hrec, ih, zero_mul]
  have hge2 : ∀ j : ℕ, 2 ≤ j → gaussianCoeff (-1) 1 2 1 j = 0 := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    unfold gaussianCoeff
    rw [hz2 i, zero_mul, zero_mul, zero_div]
  have part1 : ∀ n : ℕ, productExampleCoeff n = if n = 0 then 1 else (2 : ℂ)⁻¹ := by
    intro n
    cases n with
    | zero =>
      rw [productExampleCoeff, Finset.sum_range_succ, Finset.sum_range_zero, hA, tsub_self, hg0,
        if_pos rfl]
      norm_num
    | succ m =>
      have hz : ∑ k ∈ Finset.range m, gaussianCoeff 1 1 1 1 k * gaussianCoeff (-1) 1 2 1 (m + 1 - k)
          = 0 := Finset.sum_eq_zero fun k hk => by
        rw [hge2 _ (by have := Finset.mem_range.1 hk; omega), mul_zero]
      rw [productExampleCoeff, Finset.sum_range_succ, Finset.sum_range_succ, hz, hA, hA,
        add_tsub_cancel_left, tsub_self, hg1, hg0, if_neg (Nat.succ_ne_zero m)]
      norm_num
  refine ⟨part1, ?_⟩
  rintro ⟨p, q, a, b, w, H⟩
  have Hn : ∀ n : ℕ, 1 ≤ n → hypergeometricCoeff a b w n = 2⁻¹ := fun n hn => by
    rw [H n, part1 n, if_neg (by omega)]
  have alg : ∀ N D α β m : ℂ, N / D = 2⁻¹ → N * α * w / (D * β * m) = 2⁻¹ →
      D * (m * β) = D * (w * α) := by
    intro N D α β m e1 e2
    have hD : D ≠ 0 := by
      rintro rfl
      rw [div_zero] at e1
      norm_num at e1
    have hβ : D * β * m ≠ 0 := by
      intro hz
      rw [hz, div_zero] at e2
      norm_num at e2
    rw [div_eq_iff hD] at e1
    rw [div_eq_iff hβ] at e2
    linear_combination (-2) * e2 + (2 * α * w) * e1
  have key : ∀ n : ℕ, 1 ≤ n →
      ((n : ℂ) + 1) * ∏ j, (b j + (n : ℂ)) = w * ∏ i, (a i + (n : ℂ)) := by
    intro n hn
    have e : hypergeometricCoeff a b w (n + 1) =
        ((∏ i, risingFactorial (a i) n) * w ^ n) * (∏ i, (a i + (n : ℂ))) * w /
          (((∏ j, risingFactorial (b j) n) * (n.factorial : ℂ)) * (∏ j, (b j + (n : ℂ))) *
            ((n : ℂ) + 1)) := by
      unfold hypergeometricCoeff
      simp only [hrec, Finset.prod_mul_distrib]
      push_cast [Nat.factorial_succ]
      ring
    have hD : (∏ j, risingFactorial (b j) n) * (n.factorial : ℂ) ≠ 0 := by
      intro hz
      have e1 := Hn n hn
      unfold hypergeometricCoeff at e1
      rw [hz, div_zero] at e1
      norm_num at e1
    exact mul_left_cancel₀ hD (alg _ _ _ _ _ (Hn n hn) (e ▸ Hn (n + 1) (by omega)))
  let R : Polynomial ℂ := (Polynomial.X + 1) * ∏ j, (Polynomial.C (b j) + Polynomial.X) -
    Polynomial.C w * ∏ i, (Polynomial.C (a i) + Polynomial.X)
  have hev : ∀ x : ℂ, R.eval x = (x + 1) * ∏ j, (b j + x) - w * ∏ i, (a i + x) := by
    intro x
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_prod]
  have hR : R = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot R
      (Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℂ) + 1)
        (fun m k h => by simpa using h) (fun m => ?_))
    show R.eval ((m : ℂ) + 1) = 0
    rw [hev]
    have hk := key (m + 1) (by omega)
    push_cast at hk
    linear_combination hk
  have hz0 := hev 0
  rw [hR, Polynomial.eval_zero] at hz0
  simp only [zero_add, add_zero, one_mul] at hz0
  have H1 := Hn 1 le_rfl
  have e1 : hypergeometricCoeff a b w 1 = (∏ i, a i) * w / ∏ j, b j := by
    unfold hypergeometricCoeff
    simp [h1]
  rw [e1] at H1
  have hpb : ∏ j, b j ≠ 0 := by
    intro hz
    rw [hz, div_zero] at H1
    norm_num at H1
  rw [div_eq_iff hpb] at H1
  exact hpb (by linear_combination 2 * H1 - 2 * hz0)
