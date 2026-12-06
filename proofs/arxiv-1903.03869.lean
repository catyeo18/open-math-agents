import OMAStatements.S_arxiv_1903_03869
import Mathlib

open PowerSeries

theorem OMA.aux (N : ℕ) : (∑ k ∈ Finset.range 4, (Complex.I ^ N) ^ k) / 4 = if N % 4 = 0 then 1 else 0 := by
  have hN : Complex.I ^ N = Complex.I ^ (N % 4) := by
    conv_lhs => rw [← Nat.div_add_mod N 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  rw [hN]
  have h4 : N % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize N % 4 = t at h4 ⊢
  interval_cases t <;> simp [Finset.sum_range_succ, pow_succ]

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03869.main := by
  intro f r
  ext n
  simp only [map_sum, coeff_C_mul, coeff_rescale, coeff_mk]
  have key : ∀ k : ℕ, Complex.I ^ (k * (r % 4).toNat) / 4 * ((Complex.I ^ k) ^ n * coeff n f)
      = (Complex.I ^ ((r % 4).toNat + n)) ^ k / 4 * coeff n f := by
    intro k
    rw [← pow_mul, ← pow_mul, mul_comm (_ + _) k, mul_add, pow_add]
    ring
  simp only [key]
  rw [← Finset.sum_mul, ← Finset.sum_div, OMA.aux]
  have hr0 : 0 ≤ r % 4 := Int.emod_nonneg _ (by norm_num)
  have hr1 : r % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  have hm : (((r % 4).toNat : ℕ) : ℤ) = r % 4 := Int.toNat_of_nonneg hr0
  have hiff : ((r % 4).toNat + n) % 4 = 0 ↔ ((n : ℤ) + r) % 4 = 0 := by omega
  by_cases h : ((n : ℤ) + r) % 4 = 0
  · rw [if_pos (hiff.mpr h), if_pos h, one_mul]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, zero_mul]
