import OMAStatements.S_mo_203178

/-!
# Proof of OMA.S_mo_203178.main

For any `n`, frequencies `a j ≥ 1`, and `C¹` profiles `u j`:
1. The boundary trace identity on `[0, 1]` for `(2 * t - 1) * (u j t)^2` yields
   `a j * (u j 0^2 + u j 1^2) ≤ 3 * bulk (a j) (u j) ≤ 5 * bulk (a j) (u j)`.
2. For prescribed endpoints `x j, y j`, the smooth boundary-layer blend
   `u j t = x j * (1 - t) * exp (-a j * t) + y j * t * exp (-a j * (1 - t))`
   satisfies `bulk (a j) (u j) ≤ 5 * a j * (x j^2 + y j^2)`.
Summing over `j : Fin n` proves both bounds with `K = 5`.
-/

namespace OMA.P_mo_203178

open Finset MeasureTheory OMA.S_mo_203178

private lemma bulk_nonneg (a : ℝ) (u : ℝ → ℝ) : 0 ≤ bulk a u :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma ends_le_three_bulk (a : ℝ) (ha : 1 ≤ a) (u : ℝ → ℝ) (hu : regular u) :
    ends a (u 0) (u 1) ≤ 3 * bulk a u := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu_cont : Continuous u := hu.continuous
  have hdu_cont : Continuous (deriv u) := hu.continuous_deriv (by norm_num)
  let F : ℝ → ℝ := fun t => (2 * t - 1) * (u t) ^ 2
  let g : ℝ → ℝ := fun t => 2 * (u t) ^ 2 + (2 * t - 1) * (2 * u t * deriv u t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (g t) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    have h2 : HasDerivAt (fun s : ℝ => (u s) ^ 2) (2 * u t * deriv u t) t := by
      simpa [pow_one] using (hu_diff t).hasDerivAt.fun_pow 2
    exact h1.mul h2
  have hg_int : IntervalIntegrable g volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact (continuous_const.mul (hu_cont.pow 2)).add
      (((continuous_const.mul continuous_id).sub continuous_const).mul
        ((continuous_const.mul hu_cont).mul hdu_cont))
  have hftc : ∫ t in (0 : ℝ)..1, g t = u 0 ^ 2 + u 1 ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_int]
    dsimp [F]
    ring
  have hbulk_cont : Continuous (fun t => (deriv u t) ^ 2 + (a * u t) ^ 2) :=
    (hdu_cont.pow 2).add ((continuous_const.mul hu_cont).pow 2)
  have hbulk_int : IntervalIntegrable (fun t => (deriv u t) ^ 2 + (a * u t) ^ 2) volume 0 1 :=
    hbulk_cont.intervalIntegrable 0 1
  have hmono : ∫ t in (0 : ℝ)..1, a * g t ≤
      ∫ t in (0 : ℝ)..1, 3 * ((deriv u t) ^ 2 + (a * u t) ^ 2) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hg_int.const_mul a) (hbulk_int.const_mul 3) fun t ht => ?_
    dsimp [g]
    have hsq1 : 0 ≤ (a * u t - (2 * t - 1) * deriv u t) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (u t) ^ 2 := sq_nonneg _
    have hsq3 : 0 ≤ (deriv u t) ^ 2 := sq_nonneg _
    have hrem : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have hrem_d : 0 ≤ 4 * t * (1 - t) * (deriv u t) ^ 2 := by
      have : 4 * t * (1 - t) * (deriv u t) ^ 2 = 4 * (t * (1 - t)) * (deriv u t) ^ 2 := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg (by norm_num) hrem) hsq3
    have hquad : 0 ≤ 2 * a * (a - 1) * (u t) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ha)) hsq2
    nlinarith
  rw [intervalIntegral.integral_const_mul, hftc] at hmono
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hmono

private noncomputable def extProfile (a x y t : ℝ) : ℝ :=
  x * ((1 - t) * Real.exp (-a * t)) + y * (t * Real.exp (-a * (1 - t)))

private lemma extProfile_regular (a x y : ℝ) : regular (extProfile a x y) := by
  unfold regular extProfile
  refine (ContDiff.mul contDiff_const
    ((contDiff_const.sub contDiff_id).mul (ContDiff.exp (contDiff_const.mul contDiff_id)))).add ?_
  exact ContDiff.mul contDiff_const
    (contDiff_id.mul (ContDiff.exp (contDiff_const.mul (contDiff_const.sub contDiff_id))))

private lemma extProfile_zero (a x y : ℝ) : extProfile a x y 0 = x := by
  simp [extProfile]

private lemma extProfile_one (a x y : ℝ) : extProfile a x y 1 = y := by
  simp [extProfile]

private lemma extProfile_deriv (a x y t : ℝ) :
    deriv (extProfile a x y) t =
      x * (-(1 + a * (1 - t)) * Real.exp (-a * t)) +
        y * ((1 + a * t) * Real.exp (-a * (1 - t))) := by
  have hlin1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have hexp1 : HasDerivAt (fun s : ℝ => Real.exp (-a * s)) ((-a) * Real.exp (-a * t)) t := by
    have hinner : HasDerivAt (fun s : ℝ => -a * s) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    simpa [mul_comm] using hinner.exp
  have h1 : HasDerivAt (fun s : ℝ => (1 - s) * Real.exp (-a * s))
      ((-1) * Real.exp (-a * t) + (1 - t) * ((-a) * Real.exp (-a * t))) t :=
    hlin1.mul hexp1
  have hexp2 : HasDerivAt (fun s : ℝ => Real.exp (-a * (1 - s))) (a * Real.exp (-a * (1 - t))) t := by
    have hinner : HasDerivAt (fun s : ℝ => -a * (1 - s)) a t := by
      simpa using hlin1.const_mul (-a)
    simpa [mul_comm] using hinner.exp
  have h2 : HasDerivAt (fun s : ℝ => s * Real.exp (-a * (1 - s)))
      (1 * Real.exp (-a * (1 - t)) + t * (a * Real.exp (-a * (1 - t)))) t :=
    (hasDerivAt_id t).mul hexp2
  have htot := (h1.const_mul x).fun_add (h2.const_mul y)
  have hderiv : deriv (extProfile a x y) t = _ := htot.deriv
  rw [hderiv]
  ring

private lemma integral_exp_neg_two_a (a : ℝ) (ha : 1 ≤ a) :
    ∫ t in (0 : ℝ)..1, Real.exp (-2 * a * t) ≤ 1 / (2 * a) := by
  have ha0 : 0 < a := by linarith
  let F : ℝ → ℝ := fun t => -(1 / (2 * a)) * Real.exp (-2 * a * t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.exp (-2 * a * t)) t := fun t _ => by
    have hinner : HasDerivAt (fun s : ℝ => -2 * a * s) (-2 * a) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * a)
    have hexp := hinner.exp.const_mul (-(1 / (2 * a)))
    have h2a : (2 : ℝ) * a ≠ 0 := by positivity
    refine hexp.congr_deriv ?_
    calc
      -(1 / (2 * a)) * (Real.exp (-2 * a * t) * (-2 * a))
          = ((2 * a) / (2 * a)) * Real.exp (-2 * a * t) := by ring
      _ = 1 * Real.exp (-2 * a * t) := by rw [div_self h2a]
      _ = Real.exp (-2 * a * t) := one_mul _
  have hint : IntervalIntegrable (fun t => Real.exp (-2 * a * t)) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have hexp_pos : 0 < Real.exp (-2 * a * 1) := Real.exp_pos _
  have hsub : -(1 / (2 * a)) * Real.exp (-2 * a * 1) - -(1 / (2 * a)) * Real.exp (-2 * a * 0) =
      (1 - Real.exp (-2 * a * 1)) / (2 * a) := by
    simp only [mul_zero, Real.exp_zero]
    ring
  rw [hsub]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma integral_exp_neg_two_a_rev (a : ℝ) (ha : 1 ≤ a) :
    ∫ t in (0 : ℝ)..1, Real.exp (-2 * a * (1 - t)) ≤ 1 / (2 * a) := by
  have ha0 : 0 < a := by linarith
  let F : ℝ → ℝ := fun t => (1 / (2 * a)) * Real.exp (-2 * a * (1 - t))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.exp (-2 * a * (1 - t))) t := fun t _ => by
    have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hinner : HasDerivAt (fun s : ℝ => -2 * a * (1 - s)) (2 * a) t := by
      simpa using hlin.const_mul (-2 * a)
    have hexp := hinner.exp.const_mul (1 / (2 * a))
    have h2a : (2 : ℝ) * a ≠ 0 := by positivity
    refine hexp.congr_deriv ?_
    calc
      (1 / (2 * a)) * (Real.exp (-2 * a * (1 - t)) * (2 * a))
          = ((2 * a) / (2 * a)) * Real.exp (-2 * a * (1 - t)) := by ring
      _ = 1 * Real.exp (-2 * a * (1 - t)) := by rw [div_self h2a]
      _ = Real.exp (-2 * a * (1 - t)) := one_mul _
  have hint : IntervalIntegrable (fun t => Real.exp (-2 * a * (1 - t))) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have hexp_pos : 0 < Real.exp (-2 * a * (1 - 0)) := Real.exp_pos _
  have hsub : (1 / (2 * a)) * Real.exp (-2 * a * (1 - 1)) -
      (1 / (2 * a)) * Real.exp (-2 * a * (1 - 0)) =
      (1 - Real.exp (-2 * a * (1 - 0))) / (2 * a) := by
    simp only [sub_self, mul_zero, Real.exp_zero]
    ring
  rw [hsub]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma extProfile_bulk_le (a x y : ℝ) (ha : 1 ≤ a) :
    bulk a (extProfile a x y) ≤ 5 * ends a x y := by
  let u := extProfile a x y
  have hu_reg := extProfile_regular a x y
  have hu_cont : Continuous u := hu_reg.continuous
  have hdu_cont : Continuous (deriv u) := hu_reg.continuous_deriv (by norm_num)
  have hint_lhs : IntervalIntegrable (fun t => (deriv u t) ^ 2 + (a * u t) ^ 2) volume 0 1 :=
    ((hdu_cont.pow 2).add ((continuous_const.mul hu_cont).pow 2)).intervalIntegrable 0 1
  let rhs : ℝ → ℝ := fun t =>
    (10 * a ^ 2 * x ^ 2) * Real.exp (-2 * a * t) +
      (10 * a ^ 2 * y ^ 2) * Real.exp (-2 * a * (1 - t))
  have hint_e1 : IntervalIntegrable (fun t => Real.exp (-2 * a * t)) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint_e2 : IntervalIntegrable (fun t => Real.exp (-2 * a * (1 - t))) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable rhs volume 0 1 :=
    (hint_e1.const_mul (10 * a ^ 2 * x ^ 2)).add (hint_e2.const_mul (10 * a ^ 2 * y ^ 2))
  have hmono : bulk a u ≤ ∫ t in (0 : ℝ)..1, rhs t := by
    refine intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs fun t ht => ?_
    dsimp [u, rhs]
    rw [extProfile_deriv]
    dsimp [extProfile]
    set e1 := Real.exp (-a * t)
    set e2 := Real.exp (-a * (1 - t))
    have he1_sq : e1 ^ 2 = Real.exp (-2 * a * t) := by
      dsimp [e1]
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have he2_sq : e2 ^ 2 = Real.exp (-2 * a * (1 - t)) := by
      dsimp [e2]
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [← he1_sq, ← he2_sq]
    have hsplit_d :
        (x * (-(1 + a * (1 - t)) * e1) + y * ((1 + a * t) * e2)) ^ 2 ≤
          2 * (x * (-(1 + a * (1 - t)) * e1)) ^ 2 + 2 * (y * ((1 + a * t) * e2)) ^ 2 := by
      nlinarith [sq_nonneg (x * (-(1 + a * (1 - t)) * e1) - y * ((1 + a * t) * e2))]
    have hsplit_u :
        (a * (x * ((1 - t) * e1) + y * (t * e2))) ^ 2 ≤
          2 * (x * (a * (1 - t) * e1)) ^ 2 + 2 * (y * (a * t * e2)) ^ 2 := by
      have heq : a * (x * ((1 - t) * e1) + y * (t * e2)) =
          x * (a * (1 - t) * e1) + y * (a * t * e2) := by ring
      rw [heq]
      nlinarith [sq_nonneg (x * (a * (1 - t) * e1) - y * (a * t * e2))]
    have hb1 : (1 + a * (1 - t)) ^ 2 ≤ 4 * a ^ 2 := by
      have h0 : 0 ≤ 1 + a * (1 - t) := by nlinarith [ht.1, ht.2]
      have h1 : 1 + a * (1 - t) ≤ 2 * a := by nlinarith [ht.1, ht.2]
      nlinarith
    have hb2 : (1 + a * t) ^ 2 ≤ 4 * a ^ 2 := by
      have h0 : 0 ≤ 1 + a * t := by nlinarith [ht.1, ht.2]
      have h1 : 1 + a * t ≤ 2 * a := by nlinarith [ht.1, ht.2]
      nlinarith
    have hb3 : (a * (1 - t)) ^ 2 ≤ a ^ 2 := by
      have h0 : 0 ≤ a * (1 - t) := by nlinarith [ht.1, ht.2]
      have h1 : a * (1 - t) ≤ a := by nlinarith [ht.1, ht.2]
      nlinarith
    have hb4 : (a * t) ^ 2 ≤ a ^ 2 := by
      have h0 : 0 ≤ a * t := by nlinarith [ht.1, ht.2]
      have h1 : a * t ≤ a := by nlinarith [ht.1, ht.2]
      nlinarith
    have hxe1 : 0 ≤ x ^ 2 * e1 ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hye2 : 0 ≤ y ^ 2 * e2 ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hdx : (x * (-(1 + a * (1 - t)) * e1)) ^ 2 ≤ 4 * a ^ 2 * (x ^ 2 * e1 ^ 2) := by
      have : (x * (-(1 + a * (1 - t)) * e1)) ^ 2 = (1 + a * (1 - t)) ^ 2 * (x ^ 2 * e1 ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hb1 hxe1
    have hdy : (y * ((1 + a * t) * e2)) ^ 2 ≤ 4 * a ^ 2 * (y ^ 2 * e2 ^ 2) := by
      have : (y * ((1 + a * t) * e2)) ^ 2 = (1 + a * t) ^ 2 * (y ^ 2 * e2 ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hb2 hye2
    have hux : (x * (a * (1 - t) * e1)) ^ 2 ≤ a ^ 2 * (x ^ 2 * e1 ^ 2) := by
      have : (x * (a * (1 - t) * e1)) ^ 2 = (a * (1 - t)) ^ 2 * (x ^ 2 * e1 ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hb3 hxe1
    have huy : (y * (a * t * e2)) ^ 2 ≤ a ^ 2 * (y ^ 2 * e2 ^ 2) := by
      have : (y * (a * t * e2)) ^ 2 = (a * t) ^ 2 * (y ^ 2 * e2 ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hb4 hye2
    linarith
  have hrhs_val : ∫ t in (0 : ℝ)..1, rhs t =
      ((10 * a ^ 2 * x ^ 2) * ∫ t in (0 : ℝ)..1, Real.exp (-2 * a * t)) +
        ((10 * a ^ 2 * y ^ 2) * ∫ t in (0 : ℝ)..1, Real.exp (-2 * a * (1 - t))) := by
    dsimp [rhs]
    rw [intervalIntegral.integral_add (hint_e1.const_mul _) (hint_e2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have ha0 : 0 < a := by linarith
  have hi1 := integral_exp_neg_two_a a ha
  have hi2 := integral_exp_neg_two_a_rev a ha
  have h1 : (10 * a ^ 2 * x ^ 2) * ∫ t in (0 : ℝ)..1, Real.exp (-2 * a * t) ≤
      (10 * a ^ 2 * x ^ 2) * (1 / (2 * a)) :=
    mul_le_mul_of_nonneg_left hi1 (by positivity)
  have h2 : (10 * a ^ 2 * y ^ 2) * ∫ t in (0 : ℝ)..1, Real.exp (-2 * a * (1 - t)) ≤
      (10 * a ^ 2 * y ^ 2) * (1 / (2 * a)) :=
    mul_le_mul_of_nonneg_left hi2 (by positivity)
  have halg : (10 * a ^ 2 * x ^ 2) * (1 / (2 * a)) + (10 * a ^ 2 * y ^ 2) * (1 / (2 * a)) =
      5 * ends a x y := by
    dsimp [ends]
    field_simp [ha0.ne']
    ring
  dsimp [u] at hmono
  linarith

end OMA.P_mo_203178

open Finset OMA.S_mo_203178 OMA.P_mo_203178 in
theorem OMA.solution : type_of% @OMA.S_mo_203178.main := by
  refine ⟨5, by norm_num, fun n a ha => ?_⟩
  constructor
  · intro u hu
    calc
      ∑ j, ends (a j) (u j 0) (u j 1)
          ≤ ∑ j, (5 * bulk (a j) (u j)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h3 := ends_le_three_bulk (a j) (ha j) (u j) (hu j)
            have h0 := bulk_nonneg (a j) (u j)
            linarith
      _ = 5 * ∑ j, bulk (a j) (u j) := (Finset.mul_sum _ _ _).symm
  · intro x y
    refine ⟨fun j => extProfile (a j) (x j) (y j), fun j =>
      ⟨extProfile_regular (a j) (x j) (y j),
        extProfile_zero (a j) (x j) (y j),
        extProfile_one (a j) (x j) (y j)⟩, ?_⟩
    calc
      ∑ j, bulk (a j) (extProfile (a j) (x j) (y j))
          ≤ ∑ j, (5 * ends (a j) (x j) (y j)) :=
            Finset.sum_le_sum fun j _ => extProfile_bulk_le (a j) (x j) (y j) (ha j)
      _ = 5 * ∑ j, ends (a j) (x j) (y j) := (Finset.mul_sum _ _ _).symm
