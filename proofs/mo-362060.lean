import OMAStatements.S_mo_362060

/-!
# Proof of MathOverflow 362060

Write `A(X) = factors m v = ∏ i, (X - C (v i))` and `P(X) = basePoly n m v = X^(n - m) * A(X)`.
Since `A(X)` is monic of degree `m > 0`, `criticalPart n m v = (n - m) * A(X) + X * A'(X)` has
degree at most `m` and `m`-th coefficient `(n - m) + m = n ≠ 0`, hence has degree exactly `m`
and `m` roots in `ℂ` counted with multiplicity. Consequently `criticalValues n m v` is monic
of degree `m`, and for any `z ≠ 0`:
* every root `w` of `P(X) - z^n` satisfies `P(w) = z^n ≠ 0` and thus `w ≠ 0` (since `n - m > 0`);
* because `P'(X) = X^(n - m - 1) * criticalPart n m v`, at `w ≠ 0` we have
  `P'(w) = 0 ↔ (criticalPart n m v).IsRoot w`;
* hence `P(X) - z^n` and its derivative share a root iff `z^n = P(w)` for some root `w` of
  `criticalPart n m v`, i.e., iff `(criticalValues n m v).eval (z^n) = 0`.
-/

namespace OMA.S_mo_362060_proof

open Polynomial
open OMA.S_mo_362060

private lemma factors_monic (m : ℕ) (v : Fin m → ℂ) : (factors m v).Monic := by
  unfold factors
  exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (v i)

private lemma factors_natDegree (m : ℕ) (v : Fin m → ℂ) : (factors m v).natDegree = m := by
  unfold factors
  rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (v i)]
  simp

private lemma criticalPart_natDegree {n m : ℕ} (v : Fin m → ℂ) (hm : 0 < m) (hmn : m < n) :
    (criticalPart n m v).natDegree = m := by
  have hA_mon : (factors m v).Monic := factors_monic m v
  have hA_deg : (factors m v).natDegree = m := factors_natDegree m v
  have hderiv_deg : ((factors m v).derivative).natDegree ≤ m - 1 := by
    calc ((factors m v).derivative).natDegree ≤ (factors m v).natDegree - 1 :=
          natDegree_derivative_le (factors m v)
      _ = m - 1 := by rw [hA_deg]
  have hXderiv_deg : (X * (factors m v).derivative).natDegree ≤ m := by
    calc (X * (factors m v).derivative).natDegree
        ≤ X.natDegree + ((factors m v).derivative).natDegree := natDegree_mul_le
      _ ≤ 1 + (m - 1) := by rw [natDegree_X]; omega
      _ = m := by omega
  have hC_deg : (C ((n - m : ℕ) : ℂ) * factors m v).natDegree ≤ m := by
    calc (C ((n - m : ℕ) : ℂ) * factors m v).natDegree
        ≤ (C ((n - m : ℕ) : ℂ)).natDegree + (factors m v).natDegree := natDegree_mul_le
      _ = m := by rw [natDegree_C, zero_add, hA_deg]
  have hle : (criticalPart n m v).natDegree ≤ m := by
    unfold criticalPart
    exact (natDegree_add_le _ _).trans (max_le hC_deg hXderiv_deg)
  have hcoeff : (criticalPart n m v).coeff m = (n : ℂ) := by
    unfold criticalPart
    have hm_succ : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hX_coeff : (X * (factors m v).derivative).coeff m =
        (factors m v).derivative.coeff (m - 1) := by
      have h : (X * (factors m v).derivative).coeff (m - 1 + 1) =
          (factors m v).derivative.coeff (m - 1) := by
        rw [mul_comm X, coeff_mul_X]
      rwa [hm_succ] at h
    rw [coeff_add, coeff_C_mul, hX_coeff]
    have hA_coeff : (factors m v).coeff m = 1 := by
      have h := hA_mon.coeff_natDegree
      rwa [hA_deg] at h
    have hderiv_coeff : (factors m v).derivative.coeff (m - 1) = (m : ℂ) := by
      rw [coeff_derivative, hm_succ, hA_coeff, one_mul]
      exact_mod_cast hm_succ
    have hsub : ((n - m : ℕ) : ℂ) = (n : ℂ) - (m : ℂ) := by
      push_cast [hmn.le]
      ring
    rw [hA_coeff, hderiv_coeff, hsub]
    ring
  have hcoeff_ne : (criticalPart n m v).coeff m ≠ 0 := by
    rw [hcoeff]
    exact Nat.cast_ne_zero.mpr (by omega)
  exact le_antisymm hle (le_natDegree_of_ne_zero hcoeff_ne)

private lemma criticalPart_ne_zero {n m : ℕ} (v : Fin m → ℂ) (hm : 0 < m) (hmn : m < n) :
    criticalPart n m v ≠ 0 := by
  intro h0
  have hdeg := criticalPart_natDegree v hm hmn
  rw [h0, natDegree_zero] at hdeg
  omega

private lemma criticalPart_roots_card {n m : ℕ} (v : Fin m → ℂ) (hm : 0 < m) (hmn : m < n) :
    (criticalPart n m v).roots.card = m := by
  have hsplit : (criticalPart n m v).Splits := IsAlgClosed.splits _
  rw [← hsplit.natDegree_eq_card_roots, criticalPart_natDegree v hm hmn]

private lemma basePoly_derivative {n m : ℕ} (v : Fin m → ℂ) (hmn : m < n) :
    (basePoly n m v).derivative = X ^ (n - m - 1) * criticalPart n m v := by
  unfold basePoly criticalPart
  rw [derivative_mul, derivative_X_pow]
  have hsplit : n - m = (n - m - 1) + 1 := by omega
  conv_lhs =>
    rw [hsplit, pow_succ]
  rw [← hsplit]
  ring

private lemma main_proof : type_of% @OMA.S_mo_362060.main := by
  intro n m v hm hmn
  have hmon : (criticalValues n m v).Monic := by
    unfold criticalValues
    refine monic_multiset_prod_of_monic _ _ fun p _ => ?_
    exact monic_X_sub_C _
  have hdeg : (criticalValues n m v).natDegree = m := by
    unfold criticalValues
    rw [natDegree_multiset_prod_of_monic _ fun p hp => by
      rcases Multiset.mem_map.mp hp with ⟨w, _, rfl⟩
      exact monic_X_sub_C _]
    simp only [Multiset.map_map, Function.comp_def, natDegree_X_sub_C, Multiset.map_const',
      Multiset.sum_replicate, smul_eq_mul, mul_one]
    exact criticalPart_roots_card v hm hmn
  refine ⟨hmon, hdeg, fun z hz => ?_⟩
  have hcrit_ne : criticalPart n m v ≠ 0 := criticalPart_ne_zero v hm hmn
  have heval_nz : (criticalValues n m v).eval (z ^ n) ≠ 0 ↔
      ∀ w : ℂ, (criticalPart n m v).IsRoot w → (basePoly n m v).eval w ≠ z ^ n := by
    unfold criticalValues
    rw [eval_multiset_prod, ne_eq, Multiset.prod_eq_zero_iff]
    constructor
    · intro h w hw heqw
      apply h
      refine Multiset.mem_map.mpr ⟨X - C ((basePoly n m v).eval w), ?_, ?_⟩
      · exact Multiset.mem_map.mpr ⟨w, (mem_roots hcrit_ne).mpr hw, rfl⟩
      · simp [heqw]
    · intro h hmem
      rcases Multiset.mem_map.mp hmem with ⟨p, hp, hp0⟩
      rcases Multiset.mem_map.mp hp with ⟨w, hw, rfl⟩
      have hsub : z ^ n - (basePoly n m v).eval w = 0 := by simpa using hp0
      exact h w ((mem_roots hcrit_ne).mp hw) (sub_eq_zero.mp hsub).symm
  rw [heval_nz]
  have hderiv_eq : (shiftedPoly n m v z).derivative = X ^ (n - m - 1) * criticalPart n m v := by
    unfold shiftedPoly
    rw [derivative_sub, derivative_C, sub_zero, basePoly_derivative v hmn]
  constructor
  · intro h w hcrit heqw
    have hroot : (shiftedPoly n m v z).IsRoot w := by
      rw [IsRoot, shiftedPoly, eval_sub, eval_C, heqw, sub_self]
    apply h w hroot
    rw [IsRoot, hderiv_eq, eval_mul, hcrit.eq_zero, mul_zero]
  · intro h w hroot hdroot
    have heqw : (basePoly n m v).eval w = z ^ n := by
      rw [IsRoot, shiftedPoly, eval_sub, eval_C, sub_eq_zero] at hroot
      exact hroot
    have hw0 : w ≠ 0 := by
      intro hzero
      have hval0 : (basePoly n m v).eval 0 = 0 := by
        unfold basePoly
        rw [eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]
      rw [hzero, hval0] at heqw
      exact pow_ne_zero n hz heqw.symm
    rw [IsRoot, hderiv_eq, eval_mul, eval_pow, eval_X, mul_eq_zero] at hdroot
    rcases hdroot with hpow0 | hcrit
    · exact pow_ne_zero (n - m - 1) hw0 hpow0
    · exact h w hcrit heqw

end OMA.S_mo_362060_proof

open OMA.S_mo_362060_proof in
theorem OMA.solution : type_of% @OMA.S_mo_362060.main := main_proof
