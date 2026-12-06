import OMAStatements.S_mo_431780
import Mathlib

namespace OMA.S_mo_431780

open Matrix

private lemma exists_coercive {n : ℕ} (B : Mat n) (hB : B.det ≠ 0) :
    ∃ lam : ℝ, 0 < lam ∧ Coercive B lam := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hunit
  let C : ℝ := (∑ i : Fin n, ∑ j : Fin n, (B⁻¹ i j) ^ 2) + 1
  have hC_ge : 1 ≤ C := by
    have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (B⁻¹ i j) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    linarith
  have hC_pos : 0 < C := by linarith
  refine ⟨1 / C, one_div_pos.mpr hC_pos, ?_⟩
  intro x
  let y := B.mulVec x
  have hxy : B⁻¹.mulVec y = x := by
    simp [y, Matrix.mulVec_mulVec, hinv]
  have hle : ∑ i : Fin n, (x i) ^ 2 ≤
      (∑ i : Fin n, ∑ j : Fin n, (B⁻¹ i j) ^ 2) * ∑ j : Fin n, (y j) ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hxi : x i = ∑ j : Fin n, B⁻¹ i j * y j := by
      have := congr_fun hxy i
      simpa [Matrix.mulVec, dotProduct] using this.symm
    rw [hxi]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => B⁻¹ i j) (fun j => y j)
  have hy_nonneg : 0 ≤ ∑ j : Fin n, (y j) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hleC : ∑ i : Fin n, (x i) ^ 2 ≤ C * ∑ j : Fin n, (y j) ^ 2 := by
    have : (∑ i : Fin n, ∑ j : Fin n, (B⁻¹ i j) ^ 2) ≤ C := by linarith
    exact le_trans hle (mul_le_mul_of_nonneg_right this hy_nonneg)
  rw [one_div_mul_eq_div, div_le_iff₀ hC_pos]
  linarith

private noncomputable def schur {m : ℕ} (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => K i.succ j.succ - (K 0 0)⁻¹ * K i.succ 0 * K 0 j.succ

private noncomputable def elim {m : ℕ} (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j => if i = j then 1 else if i = 0 then -(K 0 0)⁻¹ * K 0 j else 0

private lemma elim_det {m : ℕ} (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    (elim K).det = 1 := by
  have htri : (elim K).BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      exact not_lt_of_ge (Fin.zero_le j) hij
    simp [elim, hne, hi0]
  rw [Matrix.det_of_upperTriangular htri]
  simp [elim]

private lemma elim_mulVec_cons {m : ℕ} (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (s : ℝ) (y : Fin m → ℝ) :
    (elim K).mulVec (Fin.cons s y) =
      Fin.cons (s - (K 0 0)⁻¹ * ∑ j : Fin m, K 0 j.succ * y j) y := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, elim, Fin.cons_zero, Fin.cons_succ]
    simp only [↓reduceIte, one_mul, Finset.mul_sum]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [(Fin.succ_ne_zero j).symm, ↓reduceIte]
    ring
  · intro i
    simp only [Matrix.mulVec, dotProduct, elim, Fin.cons_succ]
    rw [Finset.sum_eq_single i.succ]
    · simp
    · intro j _ hji
      have h1 : i.succ ≠ j := hji.symm
      have h2 : i.succ ≠ 0 := Fin.succ_ne_zero i
      simp [h1, h2]
    · intro h
      exact absurd (Finset.mem_univ _) h

private lemma schur_sym {m : ℕ} (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hK : K.transpose = K) : (schur K).transpose = schur K := by
  ext i j
  have h1 : K j.succ i.succ = K i.succ j.succ := congr_fun (congr_fun hK i.succ) j.succ
  have h2 : K j.succ 0 = K 0 j.succ := congr_fun (congr_fun hK 0) j.succ
  have h3 : K 0 i.succ = K i.succ 0 := congr_fun (congr_fun hK i.succ) 0
  simp only [transpose_apply, schur, h1, h2, h3]
  ring

private lemma quad_elim_block {m : ℕ} (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hK : K.transpose = K) (hk0 : K 0 0 ≠ 0) :
    let Q := (elim K).transpose * K * elim K
    Q 0 0 = K 0 0 ∧
    (∀ j : Fin m, Q 0 j.succ = 0) ∧
    (∀ i : Fin m, Q i.succ 0 = 0) ∧
    (∀ i j : Fin m, Q i.succ j.succ = schur K i j) := by
  have hKE_zero : ∀ r, (K * elim K) r 0 = K r 0 := by
    intro r
    simp only [Matrix.mul_apply, elim]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp
    · intro k _ hk
      simp [hk, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hKE_succ : ∀ r (j : Fin m),
      (K * elim K) r j.succ = K r j.succ - (K 0 0)⁻¹ * K 0 j.succ * K r 0 := by
    intro r j
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, elim]
    simp only [(Fin.succ_ne_zero j).symm, ↓reduceIte]
    have hrest : ∑ x : Fin m, K r x.succ * (if x.succ = j.succ then (1 : ℝ) else 0) = K r j.succ := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hxj
        have : x.succ ≠ j.succ := fun h => hxj (Fin.succ_injective _ h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsimp : ∑ x : Fin m, K r x.succ * (if x.succ = j.succ then (1 : ℝ) else if x.succ = 0 then -(K 0 0)⁻¹ * K 0 j.succ else 0) =
        ∑ x : Fin m, K r x.succ * (if x.succ = j.succ then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      simp [Fin.succ_ne_zero]
    rw [hsimp, hrest]
    ring
  have hQ_zero : ∀ c, ((elim K).transpose * K * elim K) 0 c = (K * elim K) 0 c := by
    intro c
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp [elim]
    · intro r _ hr
      simp [elim, hr, Ne.symm hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_succ : ∀ (i : Fin m) c, ((elim K).transpose * K * elim K) i.succ c =
      (K * elim K) i.succ c - (K 0 0)⁻¹ * K 0 i.succ * (K * elim K) 0 c := by
    intro i c
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [transpose_apply, elim, (Fin.succ_ne_zero i).symm, ↓reduceIte]
    have hsimp : ∑ x : Fin m, (if x.succ = i.succ then (1 : ℝ) else if x.succ = 0 then -(K 0 0)⁻¹ * K 0 i.succ else 0) * (K * elim K) x.succ c =
        ∑ x : Fin m, (if x.succ = i.succ then (1 : ℝ) else 0) * (K * elim K) x.succ c := by
      apply Finset.sum_congr rfl
      intro x _
      simp [Fin.succ_ne_zero]
    rw [hsimp, Finset.sum_eq_single i]
    · simp; ring
    · intro x _ hxi
      have : x.succ ≠ i.succ := fun h => hxi (Fin.succ_injective _ h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hQ_zero, hKE_zero]
  · intro j
    rw [hQ_zero, hKE_succ]
    field_simp [hk0]
    ring
  · intro i
    rw [hQ_succ, hKE_zero, hKE_zero]
    have hsym : K 0 i.succ = K i.succ 0 := congr_fun (congr_fun hK i.succ) 0
    rw [hsym]
    field_simp [hk0]
    ring
  · intro i j
    rw [hQ_succ, hKE_succ, hKE_succ]
    have h0 : K 0 j.succ - (K 0 0)⁻¹ * K 0 j.succ * K 0 0 = 0 := by
      field_simp [hk0]
      ring
    rw [h0, mul_zero, sub_zero]
    unfold schur
    ring

private lemma det_eq_mul_schur_det {m : ℕ} (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hK : K.transpose = K) (hk0 : K 0 0 ≠ 0) :
    K.det = K 0 0 * (schur K).det := by
  obtain ⟨h00, h0s, _, hss⟩ := quad_elim_block K hK hk0
  set Q := (elim K).transpose * K * elim K
  have hdetQ : Q.det = K.det := by
    simp [Q, Matrix.det_mul, Matrix.det_transpose, elim_det]
  rw [← hdetQ, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hzero : ∑ i : Fin m, (-1 : ℝ) ^ (i.succ : ℕ) * Q 0 i.succ *
      (Q.submatrix Fin.succ i.succ.succAbove).det = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [h0s i]
    ring
  rw [hzero, add_zero, h00]
  simp only [Fin.val_zero, pow_zero, one_mul]
  congr 1
  have hsub : Q.submatrix Fin.succ (0 : Fin (m + 1)).succAbove = schur K := by
    ext i j
    simp [Fin.succAbove_zero, hss i j]
  rw [hsub]

private lemma quad_cons_elim {m : ℕ} (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hK : K.transpose = K) (hk0 : K 0 0 ≠ 0) (s : ℝ) (y : Fin m → ℝ) :
    ((elim K).mulVec (Fin.cons s y)) ⬝ᵥ (K.mulVec ((elim K).mulVec (Fin.cons s y))) =
      K 0 0 * s ^ 2 + y ⬝ᵥ ((schur K).mulVec y) := by
  obtain ⟨h00, h0s, hs0, hss⟩ := quad_elim_block K hK hk0
  set Q := (elim K).transpose * K * elim K
  have hQ_quad : ((elim K).mulVec (Fin.cons s y)) ⬝ᵥ (K.mulVec ((elim K).mulVec (Fin.cons s y))) =
      (Fin.cons s y) ⬝ᵥ (Q.mulVec (Fin.cons s y)) := by
    symm
    simp only [Q, Matrix.mul_assoc]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        ← Matrix.mulVec_mulVec]
  rw [hQ_quad]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [h00]
  have h1 : ∑ x : Fin m, Q 0 x.succ * y x = 0 :=
    Finset.sum_eq_zero (fun x _ => by rw [h0s x, zero_mul])
  rw [h1, add_zero]
  have h2 : ∑ x : Fin m, y x * (Q x.succ 0 * s + ∑ j : Fin m, Q x.succ j.succ * y j) =
      ∑ x : Fin m, y x * ∑ j : Fin m, schur K x j * y j := by
    apply Finset.sum_congr rfl
    intro x _
    rw [hs0 x, zero_mul, zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hss x j]
  rw [h2]
  ring

private lemma det_le_det_of_quad_le :
    ∀ (m : ℕ) (N M : Matrix (Fin m) (Fin m) ℝ),
      N.transpose = N → M.transpose = M →
      (∀ x : Fin m → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (N.mulVec x)) →
      (∀ x : Fin m → ℝ, x ⬝ᵥ (N.mulVec x) ≤ x ⬝ᵥ (M.mulVec x)) →
      0 < N.det ∧ N.det ≤ M.det := by
  intro m
  induction m with
  | zero =>
    intro N M _ _ _ _
    simp
  | succ m ih =>
    intro N M hN_sym hM_sym hN_pos hNM
    have hp : 0 < N 0 0 := by
      have h0ne : (Pi.single 0 (1 : ℝ) : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        have := congr_fun h 0
        simp at this
      have := hN_pos (Pi.single 0 1) h0ne
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    have hpa : N 0 0 ≤ M 0 0 := by
      have := hNM (Pi.single 0 1)
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    have ha : 0 < M 0 0 := lt_of_lt_of_le hp hpa
    have hSN_pos : ∀ y : Fin m → ℝ, y ≠ 0 → 0 < y ⬝ᵥ ((schur N).mulVec y) := by
      intro y hy
      let v := (elim N).mulVec (Fin.cons 0 y)
      have hv_ne : v ≠ 0 := by
        intro hv
        apply hy
        ext j
        have := congr_fun hv j.succ
        dsimp only [v] at this
        rw [elim_mulVec_cons] at this
        simpa using this
      have hq := quad_cons_elim N hN_sym (ne_of_gt hp) 0 y
      have hv_pos := hN_pos v hv_ne
      linarith
    have hSNM : ∀ y : Fin m → ℝ, y ⬝ᵥ ((schur N).mulVec y) ≤ y ⬝ᵥ ((schur M).mulVec y) := by
      intro y
      let v := (elim M).mulVec (Fin.cons 0 y)
      have hvM : v ⬝ᵥ (M.mulVec v) = y ⬝ᵥ ((schur M).mulVec y) := by
        have := quad_cons_elim M hM_sym (ne_of_gt ha) 0 y
        linarith
      let s : ℝ := v 0 + (N 0 0)⁻¹ * ∑ j : Fin m, N 0 j.succ * y j
      have hv_eq : (elim N).mulVec (Fin.cons s y) = v := by
        rw [elim_mulVec_cons]
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [s]
        · intro j
          simp only [v, elim_mulVec_cons, Fin.cons_succ]
      have hvN : v ⬝ᵥ (N.mulVec v) = N 0 0 * s ^ 2 + y ⬝ᵥ ((schur N).mulVec y) := by
        rw [← hv_eq]
        exact quad_cons_elim N hN_sym (ne_of_gt hp) s y
      have hstep : v ⬝ᵥ (N.mulVec v) ≤ v ⬝ᵥ (M.mulVec v) := hNM v
      have hsq : 0 ≤ N 0 0 * s ^ 2 := mul_nonneg (le_of_lt hp) (sq_nonneg s)
      linarith
    obtain ⟨hSN_det_pos, hSN_det_le⟩ :=
      ih (schur N) (schur M) (schur_sym N hN_sym) (schur_sym M hM_sym) hSN_pos hSNM
    rw [det_eq_mul_schur_det N hN_sym (ne_of_gt hp),
        det_eq_mul_schur_det M hM_sym (ne_of_gt ha)]
    constructor
    · exact mul_pos hp hSN_det_pos
    · exact mul_le_mul hpa hSN_det_le (le_of_lt hSN_det_pos) (le_of_lt ha)

private lemma run_eq_mul_int {n : ℕ} {δ : ℝ} {B A : Mat n} {s : ℕ} (h : Run δ B A s) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, U.det ≠ 0 ∧ A = B * U.map (Int.cast : ℤ → ℝ) := by
  induction h with
  | initial =>
    refine ⟨1, by simp, ?_⟩
    have h1 : (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h1, Matrix.mul_one]
  | @size A s _ i j hij k ih =>
    obtain ⟨U, hUdet, hA⟩ := ih
    let E : Matrix (Fin n) (Fin n) ℤ :=
      fun r c => if r = c then 1 else if r = i ∧ c = j then -k else 0
    have hE_tri : E.BlockTriangular id := by
      intro r c hcr
      have hne : r ≠ c := ne_of_gt hcr
      have hnot : ¬(r = i ∧ c = j) := by
        rintro ⟨rfl, rfl⟩
        exact not_lt_of_gt hij hcr
      simp [E, hne, hnot]
    have hE_det : E.det = 1 := by
      rw [Matrix.det_of_upperTriangular hE_tri]
      simp [E]
    have hred : reduce A i j k = A * E.map (Int.cast : ℤ → ℝ) := by
      ext row col
      rw [Matrix.mul_apply]
      simp only [reduce, Matrix.map_apply]
      dsimp only [E]
      by_cases hcol : col = j
      · subst col
        have hij_ne : i ≠ j := ne_of_lt hij
        have hsum_eq : ∑ r : Fin n, A row r * (↑(if r = j then (1 : ℤ) else if r = i ∧ j = j then -k else 0) : ℝ) =
            ∑ r : Fin n, ((if r = j then A row j else 0) + (if r = i then -(k : ℝ) * A row i else 0)) := by
          apply Finset.sum_congr rfl
          intro r _
          by_cases hrj : r = j
          · subst hrj
            simp [Ne.symm hij_ne]
          · by_cases hri : r = i
            · subst hri
              simp [hij_ne]
              ring
            · simp [hrj, hri]
        rw [hsum_eq, Finset.sum_add_distrib]
        simp
        ring
      · rw [if_neg hcol]
        rw [Finset.sum_eq_single col]
        · simp
        · intro r _ hr
          simp [hr, hcol]
        · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨U * E, ?_, ?_⟩
    · rw [Matrix.det_mul, hE_det, mul_one]
      exact hUdet
    · have hmap : (U * E).map (Int.cast : ℤ → ℝ) =
          U.map (Int.cast : ℤ → ℝ) * E.map (Int.cast : ℤ → ℝ) := by
        ext r c
        rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply]
        simp [Matrix.map_apply]
      rw [hred, hA, Matrix.mul_assoc, hmap]
  | @swap A s _ i j hij test ih =>
    obtain ⟨U, hUdet, hA⟩ := ih
    let P : Matrix (Fin n) (Fin n) ℤ := fun r c => if r = Equiv.swap i j c then 1 else 0
    have hP_sq : P * P = 1 := by
      ext r c
      rw [Matrix.mul_apply, Matrix.one_apply]
      dsimp only [P]
      rw [Finset.sum_eq_single (Equiv.swap i j c)]
      · simp
      · intro k _ hk
        simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP_det : P.det ≠ 0 := by
      intro h0
      have := congr_arg Matrix.det hP_sq
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    have hexch : exchange A i j = A * P.map (Int.cast : ℤ → ℝ) := by
      ext row col
      rw [Matrix.mul_apply]
      simp only [exchange, Matrix.submatrix_apply, id_eq, Matrix.map_apply]
      dsimp only [P]
      rw [Finset.sum_eq_single (Equiv.swap i j col)]
      · simp
      · intro r _ hr
        simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨U * P, ?_, ?_⟩
    · rw [Matrix.det_mul]
      exact mul_ne_zero hUdet hP_det
    · have hmap : (U * P).map (Int.cast : ℤ → ℝ) =
          U.map (Int.cast : ℤ → ℝ) * P.map (Int.cast : ℤ → ℝ) := by
        ext r c
        rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply]
        simp [Matrix.map_apply]
      rw [hexch, hA, Matrix.mul_assoc, hmap]

private lemma prefixDet_lower_bound {n : ℕ} {B A : Mat n} {lam : ℝ}
    (hlam : 0 < lam) (hcoerc : Coercive B lam)
    (U : Matrix (Fin n) (Fin n) ℤ) (hUdet : U.det ≠ 0)
    (hA : A = B * U.map (Int.cast : ℤ → ℝ)) (j : Fin n) :
    lam ^ j.val ≤ prefixDet A j := by
  let ι : Fin j.val → Fin n := fun k => ⟨k.val, lt_trans k.isLt j.isLt⟩
  let Uj : Matrix (Fin n) (Fin j.val) ℤ := U.submatrix id ι
  let UjR : Matrix (Fin n) (Fin j.val) ℝ := Uj.map (Int.cast : ℤ → ℝ)
  let Aj : Matrix (Fin n) (Fin j.val) ℝ := A.submatrix id ι
  have hAj : Aj = B * UjR := by
    ext r k
    rw [Matrix.mul_apply]
    dsimp only [Aj, UjR]
    simp only [Matrix.submatrix_apply, id_eq, Matrix.map_apply, hA, Matrix.mul_apply]
    dsimp only [Uj]
    simp only [Matrix.submatrix_apply, id_eq]
  let GZ : Matrix (Fin j.val) (Fin j.val) ℤ := Uj.transpose * Uj
  let GR : Matrix (Fin j.val) (Fin j.val) ℝ := UjR.transpose * UjR
  have hGR_map : GR = GZ.map (Int.cast : ℤ → ℝ) := by
    ext a b
    dsimp only [GR, GZ]
    rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp [UjR]
  have hGR_sym : GR.transpose = GR := by
    ext a b
    dsimp only [GR]
    rw [Matrix.transpose_apply, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro _ _
    simp [mul_comm]
  have hM_sym : (Aj.transpose * Aj).transpose = Aj.transpose * Aj := by
    ext a b
    rw [Matrix.transpose_apply, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro _ _
    simp [mul_comm]
  have hGR_quad : ∀ x : Fin j.val → ℝ, x ⬝ᵥ (GR.mulVec x) = ∑ r : Fin n, (UjR.mulVec x r) ^ 2 := by
    intro x
    have h1 : x ⬝ᵥ (GR.mulVec x) = (UjR.mulVec x) ⬝ᵥ (UjR.mulVec x) := by
      simp only [GR]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h1]
    simp [dotProduct, sq]
  have hUR_det : (U.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    have hdet : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) U).symm
    rw [hdet]
    exact_mod_cast hUdet
  have hGR_pos : ∀ x : Fin j.val → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (GR.mulVec x) := by
    intro x hx
    rw [hGR_quad]
    let xext : Fin n → ℝ := fun c => if h : c.val < j.val then x ⟨c.val, h⟩ else 0
    have hxext_ne : xext ≠ 0 := by
      intro h0
      apply hx
      ext k
      have := congr_fun h0 (ι k)
      simp only [xext, ι, k.isLt, ↓reduceDIte, Pi.zero_apply] at this
      exact this
    have hmul_eq : UjR.mulVec x = (U.map (Int.cast : ℤ → ℝ)).mulVec xext := by
      ext r
      simp only [Matrix.mulVec, dotProduct]
      dsimp only [UjR]
      simp only [Matrix.map_apply]
      dsimp only [Uj]
      simp only [Matrix.submatrix_apply, id_eq]
      symm
      calc
        ∑ c : Fin n, (U r c : ℝ) * xext c
            = ∑ c ∈ Finset.univ.filter (fun c : Fin n => c.val < j.val),
                (U r c : ℝ) * xext c := by
              symm
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro c _ hc
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
              simp only [xext, hc, ↓reduceDIte, mul_zero]
        _ = ∑ k : Fin j.val, (U r (ι k) : ℝ) * x k := by
              refine Finset.sum_bij (fun c hc => ⟨c.val, (Finset.mem_filter.mp hc).2⟩) ?_ ?_ ?_ ?_
              · intro c _; exact Finset.mem_univ _
              · intro c1 _ c2 _ h
                exact Fin.ext (congr_arg (fun a : Fin j.val => a.val) h)
              · intro k _
                refine ⟨ι k, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ι, k.isLt]
                · ext; rfl
              · intro c hc
                have hc' : c.val < j.val := (Finset.mem_filter.mp hc).2
                have hιc : ι ⟨c.val, hc'⟩ = c := Fin.ext rfl
                simp only [xext, hc', ↓reduceDIte, hιc]
    have hv_ne : UjR.mulVec x ≠ 0 := by
      intro hv0
      rw [hmul_eq] at hv0
      have hunit : IsUnit (U.map (Int.cast : ℤ → ℝ)).det := isUnit_iff_ne_zero.mpr hUR_det
      have hinv := Matrix.nonsing_inv_mul (U.map (Int.cast : ℤ → ℝ)) hunit
      have : xext = 0 := by
        calc
          xext = (1 : Mat n).mulVec xext := by simp
          _ = ((U.map (Int.cast : ℤ → ℝ))⁻¹ * U.map (Int.cast : ℤ → ℝ)).mulVec xext := by rw [hinv]
          _ = (U.map (Int.cast : ℤ → ℝ))⁻¹.mulVec ((U.map (Int.cast : ℤ → ℝ)).mulVec xext) := by
                rw [← Matrix.mulVec_mulVec]
          _ = 0 := by rw [hv0, Matrix.mulVec_zero]
      exact hxext_ne this
    obtain ⟨r, hr⟩ : ∃ r, UjR.mulVec x r ≠ 0 := Function.ne_iff.mp hv_ne
    have hterm : 0 < (UjR.mulVec x r) ^ 2 := sq_pos_of_ne_zero hr
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun i _ => sq_nonneg (UjR.mulVec x i)) (Finset.mem_univ r))
  have hGR_det_pos : 0 < GR.det := (det_le_det_of_quad_le j.val GR GR hGR_sym hGR_sym hGR_pos (fun _ => le_rfl)).1
  have hGR_det_ge_one : (1 : ℝ) ≤ GR.det := by
    have hdet_eq : GR.det = (GZ.det : ℝ) := by
      rw [hGR_map]
      simpa using (RingHom.map_det (Int.castRingHom ℝ) GZ).symm
    rw [hdet_eq] at hGR_det_pos ⊢
    have hGZ_pos : (0 : ℤ) < GZ.det := by exact_mod_cast hGR_det_pos
    have hGZ_ge : (1 : ℤ) ≤ GZ.det := by omega
    exact_mod_cast hGZ_ge
  let N : Matrix (Fin j.val) (Fin j.val) ℝ := lam • GR
  have hN_sym : N.transpose = N := by
    ext a b
    dsimp only [N]
    rw [Matrix.transpose_apply, Matrix.smul_apply, Matrix.smul_apply]
    congr 1
    exact congr_fun (congr_fun hGR_sym a) b
  have hN_quad : ∀ x : Fin j.val → ℝ, x ⬝ᵥ (N.mulVec x) = lam * ∑ r : Fin n, (UjR.mulVec x r) ^ 2 := by
    intro x
    rw [← hGR_quad]
    simp only [N, dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hM_quad : ∀ x : Fin j.val → ℝ,
      x ⬝ᵥ ((Aj.transpose * Aj).mulVec x) = ∑ r : Fin n, (B.mulVec (UjR.mulVec x) r) ^ 2 := by
    intro x
    have h1 : x ⬝ᵥ ((Aj.transpose * Aj).mulVec x) = (Aj.mulVec x) ⬝ᵥ (Aj.mulVec x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h1, hAj, ← Matrix.mulVec_mulVec]
    simp [dotProduct, sq]
  have hN_pos : ∀ x : Fin j.val → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (N.mulVec x) := by
    intro x hx
    rw [hN_quad, ← hGR_quad]
    exact mul_pos hlam (hGR_pos x hx)
  have hNM : ∀ x : Fin j.val → ℝ, x ⬝ᵥ (N.mulVec x) ≤ x ⬝ᵥ ((Aj.transpose * Aj).mulVec x) := by
    intro x
    rw [hN_quad, hM_quad]
    exact hcoerc (UjR.mulVec x)
  have hdet_le := (det_le_det_of_quad_le j.val N (Aj.transpose * Aj) hN_sym hM_sym hN_pos hNM).2
  have hN_det : N.det = lam ^ j.val * GR.det := by
    dsimp only [N]
    rw [Matrix.det_smul, Fintype.card_fin]
  rw [hN_det] at hdet_le
  have hpow_le : lam ^ j.val ≤ lam ^ j.val * GR.det := by
    calc
      lam ^ j.val = lam ^ j.val * 1 := (mul_one _).symm
      _ ≤ lam ^ j.val * GR.det := mul_le_mul_of_nonneg_left hGR_det_ge_one (pow_nonneg (le_of_lt hlam) _)
  exact le_trans hpow_le hdet_le

private lemma sum_fin_val (n : ℕ) : (∑ j : Fin n, j.val) = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => k) n, Finset.sum_range_id]

private lemma potential_lower_bound {n : ℕ} {δ lam : ℝ} {B A : Mat n} {s : ℕ}
    (hlam : 0 < lam) (hcoerc : Coercive B lam) (hrun : Run δ B A s) :
    lam ^ (n * (n - 1) / 2) ≤ potential A := by
  obtain ⟨U, hUdet, hA⟩ := run_eq_mul_int hrun
  have hprod : ∏ j : Fin n, lam ^ j.val ≤ ∏ j : Fin n, prefixDet A j := by
    apply Finset.prod_le_prod
    · intro j _
      exact pow_nonneg (le_of_lt hlam) _
    · intro j _
      exact prefixDet_lower_bound hlam hcoerc U hUdet hA j
  rw [Finset.prod_pow_eq_pow_sum, sum_fin_val] at hprod
  exact hprod

private lemma prefixDet_reduce_eq {n : ℕ} (A : Mat n) (i j : Fin n) (hij : i < j) (k : ℤ)
    (m : Fin n) : prefixDet (reduce A i j k) m = prefixDet A m := by
  unfold prefixDet
  by_cases hmj : m.val ≤ j.val
  · have hsub : (reduce A i j k).submatrix id (fun c : Fin m.val => (⟨c.val, lt_trans c.isLt m.isLt⟩ : Fin n)) =
        A.submatrix id (fun c : Fin m.val => (⟨c.val, lt_trans c.isLt m.isLt⟩ : Fin n)) := by
      ext r c
      simp only [Matrix.submatrix_apply, id_eq, reduce]
      have hne : (⟨c.val, lt_trans c.isLt m.isLt⟩ : Fin n) ≠ j := by
        intro heq
        have := congr_arg Fin.val heq
        exact absurd this (ne_of_lt (lt_of_lt_of_le c.isLt hmj))
      simp [hne]
    rw [hsub]
  · push_neg at hmj
    let i' : Fin m.val := ⟨i.val, lt_trans hij hmj⟩
    let j' : Fin m.val := ⟨j.val, hmj⟩
    have hij' : i' < j' := hij
    let E : Matrix (Fin m.val) (Fin m.val) ℝ :=
      fun r c => if r = c then 1 else if r = i' ∧ c = j' then -(k : ℝ) else 0
    have hE_tri : E.BlockTriangular id := by
      intro r c hcr
      have hne : r ≠ c := ne_of_gt hcr
      have hnot : ¬(r = i' ∧ c = j') := by
        rintro ⟨rfl, rfl⟩
        exact not_lt_of_gt hij' hcr
      simp [E, hne, hnot]
    have hE_det : E.det = 1 := by
      rw [Matrix.det_of_upperTriangular hE_tri]
      simp [E]
    let Am := A.submatrix id (fun c : Fin m.val => (⟨c.val, lt_trans c.isLt m.isLt⟩ : Fin n))
    let Rm := (reduce A i j k).submatrix id (fun c : Fin m.val => (⟨c.val, lt_trans c.isLt m.isLt⟩ : Fin n))
    have hRm : Rm = Am * E := by
      ext row col
      rw [Matrix.mul_apply]
      simp only [Rm, Am, Matrix.submatrix_apply, id_eq, reduce, E]
      by_cases hcol : col = j'
      · subst hcol
        have hcol_eq : (⟨j'.val, lt_trans j'.isLt m.isLt⟩ : Fin n) = j := by
          ext; rfl
        rw [if_pos hcol_eq]
        have hij'_ne : i' ≠ j' := ne_of_lt hij'
        have hsum_eq : ∑ r : Fin m.val, A row ⟨r.val, lt_trans r.isLt m.isLt⟩ *
              (if r = j' then (1 : ℝ) else if r = i' ∧ j' = j' then -(k : ℝ) else 0) =
            ∑ r : Fin m.val, ((if r = j' then A row j else 0) + (if r = i' then -(k : ℝ) * A row i else 0)) := by
          apply Finset.sum_congr rfl
          intro r _
          by_cases hrj : r = j'
          · subst hrj
            simp [Ne.symm hij'_ne, j']
          · by_cases hri : r = i'
            · subst hri
              simp [hij'_ne, i']
              ring
            · simp [hrj, hri]
        rw [hsum_eq, Finset.sum_add_distrib]
        simp
        ring
      · have hcol_ne : (⟨col.val, lt_trans col.isLt m.isLt⟩ : Fin n) ≠ j := by
          intro heq
          apply hcol
          exact Fin.ext (congr_arg (fun a : Fin n => a.val) heq)
        rw [if_neg hcol_ne]
        rw [Finset.sum_eq_single col]
        · simp
        · intro r _ hr
          simp [hr, hcol]
        · intro h; exact absurd (Finset.mem_univ _) h
    change (Rm.transpose * Rm).det = (Am.transpose * Am).det
    rw [hRm, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Am.transpose Am E]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hE_det]
    ring

private lemma prefixDet_exchange_eq {n : ℕ} (A : Mat n) (i j : Fin n) (hij : i.val + 1 = j.val)
    (m : Fin n) (hm : m ≠ j) : prefixDet (exchange A i j) m = prefixDet A m := by
  unfold prefixDet
  by_cases hmj : m.val < j.val
  · have hsub : (exchange A i j).submatrix id (fun c : Fin m.val => (⟨c.val, lt_trans c.isLt m.isLt⟩ : Fin n)) =
        A.submatrix id (fun c : Fin m.val => (⟨c.val, lt_trans c.isLt m.isLt⟩ : Fin n)) := by
      ext r c
      simp only [Matrix.submatrix_apply, id_eq, exchange]
      have hc := c.isLt
      have hci : (⟨c.val, lt_trans c.isLt m.isLt⟩ : Fin n) ≠ i := by
        intro heq
        have := congr_arg (fun a : Fin n => a.val) heq
        dsimp at this
        omega
      have hcj : (⟨c.val, lt_trans c.isLt m.isLt⟩ : Fin n) ≠ j := by
        intro heq
        have := congr_arg (fun a : Fin n => a.val) heq
        dsimp at this
        omega
      rw [Equiv.swap_apply_of_ne_of_ne hci hcj]
    rw [hsub]
  · have hjm : j.val < m.val := by
      have hne : m.val ≠ j.val := fun h => hm (Fin.ext h)
      omega
    let i' : Fin m.val := ⟨i.val, by omega⟩
    let j' : Fin m.val := ⟨j.val, hjm⟩
    let P : Matrix (Fin m.val) (Fin m.val) ℝ := fun r c => if r = Equiv.swap i' j' c then 1 else 0
    have hP_sq : P * P = 1 := by
      ext r c
      rw [Matrix.mul_apply, Matrix.one_apply]
      dsimp only [P]
      rw [Finset.sum_eq_single (Equiv.swap i' j' c)]
      · simp
      · intro k _ hk
        simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP_det_sq : P.det * P.det = 1 := by
      have := congr_arg Matrix.det hP_sq
      simpa [Matrix.det_mul] using this
    let Am := A.submatrix id (fun c : Fin m.val => (⟨c.val, lt_trans c.isLt m.isLt⟩ : Fin n))
    let Em := (exchange A i j).submatrix id (fun c : Fin m.val => (⟨c.val, lt_trans c.isLt m.isLt⟩ : Fin n))
    have hEm : Em = Am * P := by
      ext row col
      rw [Matrix.mul_apply]
      simp only [Em, Am, Matrix.submatrix_apply, id_eq, exchange, P]
      rw [Finset.sum_eq_single (Equiv.swap i' j' col)]
      · simp only [↓reduceIte, mul_one]
        congr 1
        by_cases hci : col = i'
        · subst hci
          have h1 : (⟨i'.val, lt_trans i'.isLt m.isLt⟩ : Fin n) = i := by ext; rfl
          rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases hcj : col = j'
          · subst hcj
            have h1 : (⟨j'.val, lt_trans j'.isLt m.isLt⟩ : Fin n) = j := by ext; rfl
            rw [h1, Equiv.swap_apply_right, Equiv.swap_apply_right]
          · have h1 : (⟨col.val, lt_trans col.isLt m.isLt⟩ : Fin n) ≠ i := by
              intro h; apply hci; exact Fin.ext (congr_arg (fun a : Fin n => a.val) h)
            have h2 : (⟨col.val, lt_trans col.isLt m.isLt⟩ : Fin n) ≠ j := by
              intro h; apply hcj; exact Fin.ext (congr_arg (fun a : Fin n => a.val) h)
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hci hcj]
      · intro r _ hr
        simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    change (Em.transpose * Em).det = (Am.transpose * Am).det
    rw [hEm, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Am.transpose Am P]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    calc
      P.det * ((Am.transpose * Am).det * P.det) = (P.det * P.det) * (Am.transpose * Am).det := by ring
      _ = 1 * (Am.transpose * Am).det := by rw [hP_det_sq]
      _ = (Am.transpose * Am).det := one_mul _

private lemma potential_upper_bound {n : ℕ} {δ lam : ℝ} {B A : Mat n} {s : ℕ}
    (hlam : 0 < lam) (hcoerc : Coercive B lam) (hδ : 0 ≤ δ) (hrun : Run δ B A s) :
    potential A ≤ δ ^ s * potential B := by
  induction hrun with
  | initial => simp
  | @size A s _ i j hij k ih =>
    have hpot : potential (reduce A i j k) = potential A := by
      unfold potential
      apply Finset.prod_congr rfl
      intro m _
      exact prefixDet_reduce_eq A i j hij k m
    rw [hpot]
    exact ih
  | @swap A s hprev i j hij test ih =>
    obtain ⟨U, hUdet, hA⟩ := run_eq_mul_int hprev
    have hpos : ∀ m : Fin n, 0 ≤ prefixDet A m := fun m =>
      le_trans (pow_nonneg (le_of_lt hlam) _) (prefixDet_lower_bound hlam hcoerc U hUdet hA m)
    have hpot_le : potential (exchange A i j) ≤ δ * potential A := by
      unfold potential
      rw [← Finset.mul_prod_erase Finset.univ (fun m => prefixDet (exchange A i j) m) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun m => prefixDet A m) (Finset.mem_univ j)]
      have herase : ∏ m ∈ Finset.univ.erase j, prefixDet (exchange A i j) m =
          ∏ m ∈ Finset.univ.erase j, prefixDet A m := by
        apply Finset.prod_congr rfl
        intro m hm
        exact prefixDet_exchange_eq A i j hij m (Finset.ne_of_mem_erase hm)
      rw [herase, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right (le_of_lt test)
      exact Finset.prod_nonneg (fun m _ => hpos m)
    calc
      potential (exchange A i j) ≤ δ * potential A := hpot_le
      _ ≤ δ * (δ ^ s * potential B) := mul_le_mul_of_nonneg_left ih hδ
      _ = δ ^ (s + 1) * potential B := by rw [pow_succ']; ring

end OMA.S_mo_431780

theorem OMA.solution : type_of% @OMA.S_mo_431780.main := by
  intro n B hB
  refine ⟨OMA.S_mo_431780.exists_coercive B hB, ?_⟩
  intro lam δ hlam hcoerc hδ1 _ A s hrun
  exact ⟨OMA.S_mo_431780.potential_lower_bound hlam hcoerc hrun,
    OMA.S_mo_431780.potential_upper_bound hlam hcoerc (by linarith) hrun⟩
