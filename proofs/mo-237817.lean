import OMAStatements.S_mo_237817
import Mathlib

/-!
# Proof of MathOverflow 237817 (Regular nilpotent in sl_n in characteristic 0 and characteristic p)

For the nilpotent shift matrix `e = shift R n` over any commutative ring `R`,
`(e^k)_{i,j} = 1` iff `j = i + k` and `0` otherwise, so `e^k = 0` whenever `n ≤ k`.
Since left and right multiplication by `e` commute, the `m`-fold adjoint iterate satisfies
`(ad e)^[m] X = ∑ k ∈ range (m + 1), ((-1)^(m - k) * C(m, k)) • (e^k * X * e^(m - k))`.
Over `ℚ`, every term at `m = 2n - 1` has `k ≥ n` or `2n - 1 - k ≥ n` and vanishes, whereas
for `X = E_{n-1, 0}` at `m = 2n - 2` only `k = n - 1` survives with nonzero `(0, n-1)` entry.
Over `ZMod p` for prime `p ≥ n`, `p ∣ C(p, k)` kills `0 < k < p` and `e^p = 0` kills `k = 0, p`.
-/

namespace OMA.P_mo_237817

open OMA.S_mo_237817

private lemma shift_pow_apply {R : Type} [CommRing R] (n k : ℕ) (i j : Fin n) :
    (shift R n ^ k) i j = if j.val = i.val + k then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero, Fin.ext_iff]
    by_cases h : i.val = j.val <;> simp [h, eq_comm]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, shift, Matrix.of_apply]
    by_cases hlt : i.val + k < n
    · let t0 : Fin n := ⟨i.val + k, hlt⟩
      rw [Finset.sum_eq_single t0]
      · simp only [t0, ite_true, one_mul]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 (by omega)
        · exfalso; exact h1 (by omega)
        · rfl
      · intro t _ ht
        have htval : t.val ≠ i.val + k := fun heq => ht (Fin.ext heq)
        simp [htval]
      · intro hmem
        exact absurd (Finset.mem_univ t0) hmem
    · have hzero : ∀ t : Fin n, (if t.val = i.val + k then (1 : R) else 0) *
          (if j.val = t.val + 1 then 1 else 0) = 0 := by
        intro t
        have hne : t.val ≠ i.val + k := by have := t.isLt; omega
        simp [hne]
      rw [Finset.sum_eq_zero (fun t _ => hzero t)]
      have hne : j.val ≠ i.val + (k + 1) := by have := j.isLt; omega
      simp [hne]

private lemma shift_pow_eq_zero {R : Type} [CommRing R] {n k : ℕ} (hk : n ≤ k) :
    shift R n ^ k = 0 := by
  ext i j
  rw [shift_pow_apply, Matrix.zero_apply]
  have hne : j.val ≠ i.val + k := by have := j.isLt; omega
  simp [hne]

private lemma ad_iterate_eq_sum {R : Type} [CommRing R] {n : ℕ}
    (e X : Matrix (Fin n) (Fin n) R) (m : ℕ) :
    (ad e)^[m] X =
      ∑ k ∈ Finset.range (m + 1),
        ((-1 : R) ^ (m - k) * (Nat.choose m k : R)) • (e ^ k * X * e ^ (m - k)) := by
  let F : ℕ → ℕ → Matrix (Fin n) (Fin n) R := fun d k =>
    ((-1 : R) ^ (d - k) * (Nat.choose d k : R)) • (e ^ k * X * e ^ (d - k))
  change (ad e)^[m] X = ∑ k ∈ Finset.range (m + 1), F m k
  induction m with
  | zero =>
    simp [F, Function.iterate_zero_apply]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [ad]
    have hL : e * ∑ k ∈ Finset.range (m + 1), F m k =
        ∑ k ∈ Finset.range (m + 1),
          ((-1 : R) ^ (m - k) * (Nat.choose m k : R)) • (e ^ (k + 1) * X * e ^ (m - k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [F]
      rw [mul_smul_comm]
      congr 1
      simp only [← mul_assoc, ← pow_succ']
    have hR : (∑ k ∈ Finset.range (m + 1), F m k) * e =
        ∑ k ∈ Finset.range (m + 1),
          ((-1 : R) ^ (m - k) * (Nat.choose m k : R)) • (e ^ k * X * e ^ (m - k + 1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [F]
      rw [smul_mul_assoc]
      congr 1
      simp only [mul_assoc, ← pow_succ]
    rw [hL, hR]
    rw [Finset.sum_range_succ (fun k =>
      ((-1 : R) ^ (m - k) * (Nat.choose m k : R)) • (e ^ (k + 1) * X * e ^ (m - k))) m]
    rw [Finset.sum_range_succ' (fun k =>
      ((-1 : R) ^ (m - k) * (Nat.choose m k : R)) • (e ^ k * X * e ^ (m - k + 1))) m]
    have htop : ((-1 : R) ^ (m - m) * (Nat.choose m m : R)) • (e ^ (m + 1) * X * e ^ (m - m)) =
        F (m + 1) (m + 1) := by
      simp [F]
    have hbot : -(((-1 : R) ^ (m - 0) * (Nat.choose m 0 : R)) • (e ^ 0 * X * e ^ (m - 0 + 1))) =
        F (m + 1) 0 := by
      simp only [F, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
        one_mul, ← neg_smul]
      congr 1
      rw [pow_succ']
      ring
    have hmid :
        (∑ k ∈ Finset.range m,
          ((-1 : R) ^ (m - k) * (Nat.choose m k : R)) • (e ^ (k + 1) * X * e ^ (m - k))) -
        (∑ k ∈ Finset.range m,
          ((-1 : R) ^ (m - (k + 1)) * (Nat.choose m (k + 1) : R)) •
            (e ^ (k + 1) * X * e ^ (m - (k + 1) + 1))) =
        ∑ k ∈ Finset.range m, F (m + 1) (k + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hidx : m - k = m - (k + 1) + 1 := by omega
      have hidx2 : m + 1 - (k + 1) = m - k := by omega
      rw [← hidx, sub_eq_add_neg, ← neg_smul]
      have hneg : -((-1 : R) ^ (m - (k + 1)) * (Nat.choose m (k + 1) : R)) =
          (-1 : R) ^ (m - k) * (Nat.choose m (k + 1) : R) := by
        rw [hidx, pow_succ']
        ring
      rw [hneg, ← add_smul]
      dsimp only [F]
      rw [hidx2, Nat.choose_succ_succ m k]
      congr 1
      push_cast
      ring
    have hrhs : ∑ k ∈ Finset.range (m + 2), F (m + 1) k =
        (F (m + 1) 0 + ∑ k ∈ Finset.range m, F (m + 1) (k + 1)) + F (m + 1) (m + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      abel
    rw [hrhs, ← htop, ← hbot, ← hmid]
    abel

theorem proof_main :
    (∀ n : ℕ, 2 ≤ n →
      (∀ X : Matrix (Fin n) (Fin n) ℚ, X.trace = 0 → (ad (shift ℚ n))^[2 * n - 1] X = 0) ∧
      (∃ X : Matrix (Fin n) (Fin n) ℚ, X.trace = 0 ∧ (ad (shift ℚ n))^[2 * n - 2] X ≠ 0)) ∧
    (∀ n p : ℕ, 2 ≤ n → p.Prime → n ≤ p →
      ∀ X : Matrix (Fin n) (Fin n) (ZMod p), X.trace = 0 → (ad (shift (ZMod p) n))^[p] X = 0) := by
  constructor
  · intro n hn
    constructor
    · intro X _
      rw [ad_iterate_eq_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      by_cases hkn : n ≤ k
      · rw [shift_pow_eq_zero hkn, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
      · have hk2 : n ≤ 2 * n - 1 - k := by omega
        rw [shift_pow_eq_zero hk2, Matrix.mul_zero, smul_zero]
    · let X : Matrix (Fin n) (Fin n) ℚ :=
        Matrix.of fun i j => if i.val = n - 1 ∧ j.val = 0 then 1 else 0
      refine ⟨X, ?_, ?_⟩
      · rw [Matrix.trace]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [Matrix.diag, X, Matrix.of_apply]
        have hne : ¬ (i.val = n - 1 ∧ i.val = 0) := by omega
        simp [hne]
      · intro hzero
        let i0 : Fin n := ⟨0, by omega⟩
        let j0 : Fin n := ⟨n - 1, by omega⟩
        have hentry : ((ad (shift ℚ n))^[2 * n - 2] X) i0 j0 = 0 := by
          rw [hzero, Matrix.zero_apply]
        rw [ad_iterate_eq_sum] at hentry
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hentry
        have hsingle :
            ∑ k ∈ Finset.range (2 * n - 2 + 1),
              ((-1 : ℚ) ^ (2 * n - 2 - k) * ((2 * n - 2).choose k : ℚ)) *
                ((shift ℚ n ^ k * X * shift ℚ n ^ (2 * n - 2 - k)) i0 j0) =
            ((-1 : ℚ) ^ (2 * n - 2 - (n - 1)) * ((2 * n - 2).choose (n - 1) : ℚ)) *
              ((shift ℚ n ^ (n - 1) * X * shift ℚ n ^ (2 * n - 2 - (n - 1))) i0 j0) := by
          refine Finset.sum_eq_single (n - 1) ?_ ?_
          · intro k hk hkne
            rw [Finset.mem_range] at hk
            by_cases hkn : n ≤ k
            · rw [shift_pow_eq_zero hkn, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_apply,
                mul_zero]
            · have hk2 : n ≤ 2 * n - 2 - k := by omega
              rw [shift_pow_eq_zero hk2, Matrix.mul_zero, Matrix.zero_apply, mul_zero]
          · intro hmem
            exact absurd (Finset.mem_range.mpr (by omega)) hmem
        rw [hsingle] at hentry
        have hmid_eq : 2 * n - 2 - (n - 1) = n - 1 := by omega
        rw [hmid_eq] at hentry
        have hterm1 : (shift ℚ n ^ (n - 1) * X * shift ℚ n ^ (n - 1)) i0 j0 = 1 := by
          simp only [Matrix.mul_apply, shift_pow_apply, X, Matrix.of_apply]
          rw [Finset.sum_eq_single i0]
          · rw [Finset.sum_eq_single j0]
            · simp [i0, j0]
            · intro t _ htj
              have hne : t.val ≠ n - 1 := fun h => htj (Fin.ext h)
              simp [hne]
            · intro hmem; exact absurd (Finset.mem_univ j0) hmem
          · intro s _ hsi
            have hne : s.val ≠ 0 := fun h => hsi (Fin.ext h)
            have hsum0 : ∑ x : Fin n,
                (if x.val = i0.val + (n - 1) then (1 : ℚ) else 0) *
                (if x.val = n - 1 ∧ s.val = 0 then 1 else 0) = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              simp [hne]
            rw [hsum0, zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ i0) hmem
        rw [hterm1, mul_one] at hentry
        have hpow_ne : (-1 : ℚ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hch_ne : ((2 * n - 2).choose (n - 1) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        exact mul_ne_zero hpow_ne hch_ne hentry
  · intro n p hn hp hnp X _
    rw [ad_iterate_eq_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0
      have hnp' : n ≤ p - 0 := by omega
      rw [shift_pow_eq_zero hnp', Matrix.mul_zero, smul_zero]
    · by_cases hkp : k = p
      · subst hkp
        rw [shift_pow_eq_zero hnp, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
      · have hdvd : p ∣ p.choose k := hp.dvd_choose_self hk0 (by omega)
        obtain ⟨q, hq⟩ := hdvd
        have hcast : (p.choose k : ZMod p) = 0 := by
          rw [hq, Nat.cast_mul]
          simp
        rw [hcast, mul_zero, zero_smul]

end OMA.P_mo_237817

theorem OMA.solution : type_of% @OMA.S_mo_237817.main := @OMA.P_mo_237817.proof_main
