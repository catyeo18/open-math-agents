import OMAStatements.S_mo_199855
import Mathlib

/-!
# Proof of OMA.S_mo_199855.main

For any polynomial `q : ℂ[X]`, `C (X ^ D) * q.map C - C q * X ^ D` vanishes at `X`, so it is
divisible by the monic linear polynomial `X - C X` in `Polynomial (ℂ[X])`. Evaluating under
`eval₂ (evalRingHom z) w` yields
`difference D q .eval₂ (evalRingHom z) w * (w - z) = z ^ D * q.eval w - q.eval z * w ^ D`.
When `‖z‖ = ‖w‖ = 1` and `z ≠ w`, `star z = z⁻¹` and `star w = w⁻¹`, so the evaluation of
`conjugateNumerator D p` divided by `z ^ D` equals `star (curve D p z)`. This establishes the
first equivalence.

For the crossing-value bound, if `crossingResultant D p ≠ 0`, every `v ∈ crossingValues D p`
is attained at some `(z, w)` with `‖z‖ = ‖w‖ = 1`, `z ≠ w`, where `f_z = f.map (evalRingHom z)`
and `g_z = g.map (evalRingHom z)` share the root `w`. Mapping the Sylvester matrix along
`evalRingHom z` shows `(crossingResultant D p).eval z = 0`, and since `v = curve D p z`,
choosing `z` embeds `crossingValues D p` injectively into the finite root set of
`crossingResultant D p`, bounding its cardinality by `(crossingResultant D p).natDegree`.
-/

namespace MO199855Proof

open OMA.S_mo_199855 Polynomial
open scoped BigOperators ComplexConjugate

private lemma difference_eval₂_mul (D : ℕ) (q : ℂ[X]) (z w : ℂ) :
    (difference D q).eval₂ (evalRingHom z) w * (w - z) =
      z ^ D * q.eval w - q.eval z * w ^ D := by
  let N : Polynomial (ℂ[X]) := C (X ^ D) * q.map C - C q * X ^ D
  let d : Polynomial (ℂ[X]) := X - C X
  have hN_eval : N.eval X = 0 := by
    dsimp [N]
    rw [eval_sub, eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_X,
      eval_map, eval₂_C_X]
    ring
  have hmod : N %ₘ d = 0 := by
    dsimp [d]
    rw [modByMonic_X_sub_C_eq_C_eval, hN_eval, map_zero]
  have hdiv : difference D q * d = N := by
    have h := modByMonic_add_div N d
    rw [hmod, zero_add, mul_comm] at h
    exact h
  have hev := congrArg (eval₂ (evalRingHom z) w) hdiv
  rw [eval₂_mul] at hev
  have hd_ev : d.eval₂ (evalRingHom z) w = w - z := by
    dsimp [d]
    rw [eval₂_sub, eval₂_X, eval₂_C, coe_evalRingHom, eval_X]
  have hN_ev : N.eval₂ (evalRingHom z) w = z ^ D * q.eval w - q.eval z * w ^ D := by
    dsimp [N]
    rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_X,
      coe_evalRingHom, eval_pow, eval_X, eval₂_map]
    have hcomp : (evalRingHom z).comp C = RingHom.id ℂ := by
      ext c
      simp
    rw [hcomp, eval₂_id]
  rw [hd_ev, hN_ev] at hev
  exact hev

private lemma star_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  have hmul : z * star z = 1 := by
    change z * starRingEnd ℂ z = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

private lemma norm_ne_zero_of_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro h
  rw [h, norm_zero] at hz
  norm_num at hz

private lemma conjugateNumerator_div_eq_star_curve (D : ℕ) (p : Fin (2 * D + 1) → ℂ)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (conjugateNumerator D p).eval z / z ^ D = star (curve D p z) := by
  have hz0 : z ≠ 0 := norm_ne_zero_of_eq_one hz
  have hstar : star z = z⁻¹ := star_eq_inv_of_norm_eq_one hz
  have hconj_z : starRingEnd ℂ z = z⁻¹ := hstar
  dsimp [curve, numerator, conjugateNumerator]
  rw [map_div₀, map_pow, hconj_z, eval_finsetSum, eval_finsetSum, map_sum,
    Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, eval_mul, eval_C, eval_pow, eval_X,
    map_mul, map_pow, hconj_z]
  have hi : i.val ≤ 2 * D := Nat.lt_succ_iff.mp i.isLt
  have hpow_zD : z ^ D ≠ 0 := pow_ne_zero D hz0
  have hpow_zi : z ^ i.val ≠ 0 := pow_ne_zero i.val hz0
  have hpow_inv : (z⁻¹) ^ i.val / (z⁻¹) ^ D = z ^ (2 * D - i.val) / z ^ D := by
    rw [inv_pow, inv_pow]
    field_simp [hpow_zD, hpow_zi]
    rw [← pow_mul, mul_comm D 2, ← pow_add, Nat.add_sub_of_le hi]
  calc
    conj (p i) * z ^ (2 * D - i.val) / z ^ D
        = conj (p i) * (z ^ (2 * D - i.val) / z ^ D) := by ring
    _ = conj (p i) * ((z⁻¹) ^ i.val / (z⁻¹) ^ D) := by rw [hpow_inv]
    _ = conj (p i) * (z⁻¹) ^ i.val / (z⁻¹) ^ D := by ring

private lemma part_one (D : ℕ) (p : Fin (2 * D + 1) → ℂ) :
    ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → z ≠ w →
      (curve D p z = curve D p w ↔
        (difference D (numerator D p)).eval₂ (evalRingHom z) w = 0 ∧
        (difference D (conjugateNumerator D p)).eval₂ (evalRingHom z) w = 0) := by
  intro z w hz hw hzw
  have hz0 : z ≠ 0 := norm_ne_zero_of_eq_one hz
  have hw0 : w ≠ 0 := norm_ne_zero_of_eq_one hw
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr hzw.symm
  have hnum : curve D p z = curve D p w ↔
      (difference D (numerator D p)).eval₂ (evalRingHom z) w = 0 := by
    have hmul := difference_eval₂_mul D (numerator D p) z w
    dsimp [curve]
    rw [div_eq_div_iff (pow_ne_zero D hz0) (pow_ne_zero D hw0)]
    constructor
    · intro heq
      have h0 : (difference D (numerator D p)).eval₂ (evalRingHom z) w * (w - z) = 0 := by
        rw [hmul, heq]
        ring
      exact (mul_eq_zero.mp h0).resolve_right hwz
    · intro h0
      have hsub : z ^ D * (numerator D p).eval w - (numerator D p).eval z * w ^ D = 0 := by
        rw [← hmul, h0, zero_mul]
      linear_combination -hsub
  constructor
  · intro heq
    refine ⟨hnum.mp heq, ?_⟩
    have hconj : (conjugateNumerator D p).eval z / z ^ D =
        (conjugateNumerator D p).eval w / w ^ D := by
      rw [conjugateNumerator_div_eq_star_curve D p hz,
        conjugateNumerator_div_eq_star_curve D p hw, heq]
    rw [div_eq_div_iff (pow_ne_zero D hz0) (pow_ne_zero D hw0)] at hconj
    have hmul := difference_eval₂_mul D (conjugateNumerator D p) z w
    have h0 : (difference D (conjugateNumerator D p)).eval₂ (evalRingHom z) w * (w - z) = 0 := by
      rw [hmul, hconj]
      ring
    exact (mul_eq_zero.mp h0).resolve_right hwz
  · rintro ⟨h1, _⟩
    exact hnum.mpr h1

private lemma sylvester_vecMul_zero_helper {N n : ℕ} {P : ℂ[X]} {w : ℂ}
    (hdeg : P.natDegree ≤ n) (hroot : P.eval w = 0) {j₁ : ℕ} (hj₁ : j₁ + n < N) :
    (∑ i : Fin N, w ^ i.val *
      (if (i : ℕ) ∈ Set.Icc j₁ (j₁ + n) then P.coeff ((i : ℕ) - j₁) else 0)) = 0 := by
  have hsplit : (∑ i : Fin N, w ^ i.val *
      (if (i : ℕ) ∈ Set.Icc j₁ (j₁ + n) then P.coeff ((i : ℕ) - j₁) else 0)) =
      ∑ k ∈ Finset.range (n + 1), w ^ (j₁ + k) * P.coeff k := by
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter (s := Finset.univ)]
    refine Finset.sum_bij (fun i _ => (i : ℕ) - j₁) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hi
      rw [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hi₁ hi₂
      ext
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      have hlt : j₁ + k < N := by omega
      refine ⟨⟨j₁ + k, hlt⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc]
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hi
      rw [Nat.add_sub_cancel' hi.1]
  rw [hsplit]
  have hsum : (∑ k ∈ Finset.range (n + 1), w ^ (j₁ + k) * P.coeff k) =
      w ^ j₁ * ∑ k ∈ Finset.range (n + 1), P.coeff k * w ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]
    ring
  rw [hsum, ← eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), hroot, mul_zero]

private lemma resultant_eval_eq_zero_of_common_root
    (f g : Polynomial (ℂ[X])) (z w : ℂ)
    (hf : f.eval₂ (evalRingHom z) w = 0)
    (hg : g.eval₂ (evalRingHom z) w = 0) :
    (f.resultant g (max 1 f.natDegree) (max 1 g.natDegree)).eval z = 0 := by
  let m := max 1 f.natDegree
  let n := max 1 g.natDegree
  let φ := evalRingHom z
  let fz := f.map φ
  let gz := g.map φ
  have hfz_root : fz.eval w = 0 := by rwa [eval_map]
  have hgz_root : gz.eval w = 0 := by rwa [eval_map]
  have hfz_deg : fz.natDegree ≤ m := (natDegree_map_le).trans (le_max_right _ _)
  have hgz_deg : gz.natDegree ≤ n := (natDegree_map_le).trans (le_max_right _ _)
  have hmap : φ (f.resultant g m n) = fz.resultant gz m n := by
    change φ (f.sylvester g m n).det = (fz.sylvester gz m n).det
    rw [RingHom.map_det]
    congr 1
    ext i j
    cases j using Fin.addCases with
    | left j₁ =>
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sylvester, Matrix.of_apply,
        Fin.addCases_left, coeff_map, fz, gz]
      split_ifs <;> simp
    | right j₁ =>
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sylvester, Matrix.of_apply,
        Fin.addCases_right, coeff_map, fz, gz]
      split_ifs <;> simp
  change φ (f.resultant g m n) = 0
  rw [hmap]
  change (fz.sylvester gz m n).det = 0
  refine Matrix.exists_vecMul_eq_zero_iff.mp ?_
  have hpos : 0 < m + n := by omega
  let v : Fin (m + n) → ℂ := fun i => w ^ (i : ℕ)
  refine ⟨v, ?_, ?_⟩
  · intro hv
    have hv0 := congrFun hv ⟨0, hpos⟩
    simp [v] at hv0
  · ext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    cases j using Fin.addCases with
    | left j₁ =>
      simpa [v, sylvester] using
        sylvester_vecMul_zero_helper hgz_deg hgz_root (j₁ := (j₁ : ℕ)) (by omega)
    | right j₁ =>
      simpa [v, sylvester] using
        sylvester_vecMul_zero_helper hfz_deg hfz_root (j₁ := (j₁ : ℕ)) (by omega)

theorem proof_main :
    ∀ (D : ℕ) (p : Fin (2 * D + 1) → ℂ),
      (∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → z ≠ w →
        (curve D p z = curve D p w ↔
          (difference D (numerator D p)).eval₂ (evalRingHom z) w = 0 ∧
          (difference D (conjugateNumerator D p)).eval₂ (evalRingHom z) w = 0)) ∧
      (crossingValues D p).encard ≤
        (if crossingResultant D p = 0 then ⊤ else ((crossingResultant D p).natDegree : ℕ∞)) := by
  intro D p
  refine ⟨part_one D p, ?_⟩
  by_cases hR0 : crossingResultant D p = 0
  · rw [if_pos hR0]
    exact le_top
  · rw [if_neg hR0]
    let R := crossingResultant D p
    have hsub : crossingValues D p ⊆ curve D p '' (R.roots.toFinset : Set ℂ) := by
      rintro v ⟨z, w, hz, hw, hzw, hzv, hwv⟩
      have hfg := (part_one D p z w hz hw hzw).mp (hzv.trans hwv.symm)
      refine ⟨z, Multiset.mem_toFinset.mpr ((mem_roots hR0).mpr ?_), hzv⟩
      exact resultant_eval_eq_zero_of_common_root _ _ z w hfg.1 hfg.2
    calc
      (crossingValues D p).encard
          ≤ (curve D p '' (R.roots.toFinset : Set ℂ)).encard := Set.encard_le_encard hsub
      _ ≤ (R.roots.toFinset : Set ℂ).encard := Set.encard_image_le _ _
      _ = (R.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ (R.natDegree : ℕ∞) := by
        exact_mod_cast (R.roots.toFinset_card_le.trans (card_roots' R))

end MO199855Proof

theorem OMA.solution : type_of% @OMA.S_mo_199855.main := MO199855Proof.proof_main
