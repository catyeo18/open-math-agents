import OMAStatements.S_mo_488750
import Mathlib

namespace OMA.P488750
open Finset

lemma two_pow_le_divisors (m : ℕ) (hm : m ≠ 0) : 2 ^ m.primeFactors.card ≤ m.divisors.card := by
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun s => ∏ p ∈ s, p) ?_ ?_
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_powerset] at hs
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, hm⟩
    have := Nat.prod_primeFactors_dvd m
    exact (Finset.prod_dvd_prod_of_subset s m.primeFactors (fun p => p) hs).trans this
  · intro s hs t ht hst
    rw [Finset.mem_coe, Finset.mem_powerset] at hs ht
    have h1 := Nat.primeFactors_prod (s := s) (fun p hp => Nat.prime_of_mem_primeFactors (hs hp))
    have h2 := Nat.primeFactors_prod (s := t) (fun p hp => Nat.prime_of_mem_primeFactors (ht hp))
    simp only at hst
    rw [← h1, ← h2, hst]

lemma sum_divisors_le (N : ℕ) :
    (∑ m ∈ Icc 1 N, (m.divisors.card : ℝ)) ≤ N * (1 + Real.log N) := by
  have h1 : ∀ m ∈ Icc 1 N, (m.divisors.card : ℝ) = ∑ k ∈ Icc 1 N, if k ∣ m then (1 : ℝ) else 0 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext k
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hk, hm0⟩
      have := Nat.le_of_dvd (by omega) hk
      have := Nat.pos_of_dvd_of_pos hk (by omega)
      exact ⟨⟨by omega, by omega⟩, hk⟩
    · rintro ⟨_, hk⟩
      exact ⟨hk, by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ k ∈ Icc 1 N, (∑ m ∈ Icc 1 N, if k ∣ m then (1 : ℝ) else 0) ≤ (N : ℝ) / k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have e : (Icc 1 N).filter (fun m => k ∣ m) =
        (range N.succ).filter (fun j => j ≠ 0 ∧ k ∣ j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
    rw [e, Nat.card_multiples']
    exact Nat.cast_div_le
  refine (Finset.sum_le_sum h2).trans ?_
  have h3 : (∑ k ∈ Icc 1 N, (N : ℝ) / k) = N * (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv]
  rw [h3]
  exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (Nat.cast_nonneg _)

end OMA.P488750

open Finset OMA.P488750 in
theorem OMA.solution : type_of% @OMA.S_mo_488750.main := by
  intro x hx N
  set X := ⌊x⌋₊ with hX
  have hX2 : 2 ≤ X := Nat.le_floor (by exact_mod_cast hx)
  have hXx : (X : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  set P := (range (X + 1)).filter Nat.Prime with hP
  have hterm : ∀ p ∈ P, (2 : ℝ) ^ (p + 2).primeFactors.card * Real.sqrt (p + 2) * Real.log p ≤
      Real.sqrt N * Real.log x * ((2 ^ (p + 2).primeFactors.card : ℕ) : ℝ) := by
    intro p hp
    rw [hP, Finset.mem_filter, Finset.mem_range] at hp
    have hp2 := hp.2.two_le
    have h1 : Real.sqrt (p + 2) ≤ Real.sqrt N := by
      apply Real.sqrt_le_sqrt
      show (p : ℝ) + 2 ≤ ((X + 2 : ℕ) : ℝ)
      push_cast
      have : (p : ℝ) ≤ X := by exact_mod_cast (by omega : p ≤ X)
      linarith
    have h2 : Real.log p ≤ Real.log x := by
      apply Real.log_le_log (by positivity)
      have : (p : ℝ) ≤ X := by exact_mod_cast (by omega : p ≤ X)
      linarith
    have h3 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    push_cast
    have h4 : (0 : ℝ) < 2 ^ (p + 2).primeFactors.card := by positivity
    calc (2 : ℝ) ^ (p + 2).primeFactors.card * Real.sqrt (p + 2) * Real.log p
        ≤ 2 ^ (p + 2).primeFactors.card * Real.sqrt N * Real.log x := by
          gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hsum : (∑ p ∈ P, ((2 ^ (p + 2).primeFactors.card : ℕ) : ℝ)) ≤
      ∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) := by
    calc (∑ p ∈ P, ((2 ^ (p + 2).primeFactors.card : ℕ) : ℝ))
        ≤ ∑ p ∈ P, (((p + 2).divisors.card : ℕ) : ℝ) := by
          gcongr with p hp
          exact two_pow_le_divisors _ (by omega)
      _ = ∑ m ∈ P.image (fun p => p + 2), (m.divisors.card : ℝ) := by
          rw [Finset.sum_image]
          intro a _ b _ h; simpa using h
      _ ≤ ∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm
            rw [Finset.mem_image] at hm
            obtain ⟨p, hp, rfl⟩ := hm
            rw [hP, Finset.mem_filter, Finset.mem_range] at hp
            rw [Finset.mem_Icc]
            constructor <;> omega
          · intros; positivity
  calc Real.sqrt N * Real.log x * ∑ p ∈ P, ((2 ^ (p + 2).primeFactors.card : ℕ) : ℝ)
      ≤ Real.sqrt N * Real.log x * (N * (1 + Real.log N)) := by
        gcongr
        exact hsum.trans (sum_divisors_le N)
    _ = _ := by ring
