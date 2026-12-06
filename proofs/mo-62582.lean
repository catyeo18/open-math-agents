import OMAStatements.S_mo_62582
import Mathlib

/-!
# Proof of OMA.S_mo_62582.main

Evaluates both leading asymptotic limits of the parametrized curve `(radius k, value k)`:
1. For `k > 1`, algebraic cancellation simplifies `value k = k * (√2 / u(k)^3 + 1 / v(k)^3)`
   and factors `u(k)^3 = (k - 1) * √(k - 1) * ((k + 1) * √(k + 1))`, reducing
   `value k * (radius k - 1) * √(radius k - 1)` to a function continuous at `k = 1` with limit
   `√2 * (3 / 2) * √(3 / 2)` as `k → 1⁺`.
2. Rescaling `u(k) = k * √(1 - k⁻²)` and `v(k) = k * √(2 - k⁻²)` as `k → +∞` gives
   `radius k / k → 11 / 5` and `value k * k^2 → 5 / (2 * √2)`, yielding `121 / (10 * √2)`.
-/

open Filter OMA.S_mo_62582
open scoped Topology

private lemma value_eq {k : ℝ} (hk : 1 < k) :
    value k = k * (Real.sqrt 2 / (u k) ^ 3 + 1 / (v k) ^ 3) := by
  have hk0 : 0 < k := by linarith
  have hu2 : 0 < k ^ 2 - 1 := by nlinarith
  have hv2 : 0 < 2 * k ^ 2 - 1 := by nlinarith
  have hu : 0 < u k := Real.sqrt_pos.mpr hu2
  have hv : 0 < v k := Real.sqrt_pos.mpr hv2
  have hnum : Real.sqrt (2 / (k ^ 2 - 1)) + Real.sqrt (1 / (2 * k ^ 2 - 1)) =
      Real.sqrt 2 / u k + 1 / v k := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_div zero_le_one, Real.sqrt_one]
    rfl
  have hnum_pos : 0 < Real.sqrt 2 / u k + 1 / v k := by positivity
  have hden_pos : 0 < Real.sqrt 2 / (u k) ^ 3 + 1 / (v k) ^ 3 := by positivity
  rw [value, hnum, radius, add_sub_cancel_right]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_62582.main := by
  refine ⟨?_, ?_⟩
  · let R : ℝ → ℝ := fun k =>
      ((k + 1) / k) * ((Real.sqrt 2 + u k / v k) / (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3)) + 1
    let g : ℝ → ℝ := fun k =>
      k * (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3) * R k * Real.sqrt (R k) /
        ((k + 1) * Real.sqrt (k + 1))
    have hev : ∀ᶠ k in 𝓝[>] (1 : ℝ),
        value k * (radius k - 1) * Real.sqrt (radius k - 1) = g k := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      change 1 < k at hk
      have hk0 : 0 < k := by linarith
      have hu2_pos : 0 < k ^ 2 - 1 := by nlinarith
      have hv2_pos : 0 < 2 * k ^ 2 - 1 := by nlinarith
      have hu_pos : 0 < u k := Real.sqrt_pos.mpr hu2_pos
      have hv_pos : 0 < v k := Real.sqrt_pos.mpr hv2_pos
      have hu2 : (u k) ^ 2 = k ^ 2 - 1 := Real.sq_sqrt hu2_pos.le
      have hden1 : Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3 ≠ 0 := by positivity
      have hden2 : Real.sqrt 2 / (u k) ^ 3 + 1 / (v k) ^ 3 ≠ 0 := by positivity
      have hrad : radius k - 1 = (k - 1) * R k := by
        have hsub : radius k - 1 = (radius k - k) + (k - 1) := by ring
        rw [hsub, radius, add_sub_cancel_right]
        dsimp only [R]
        have hu3 : (u k) ^ 3 = (u k) ^ 2 * u k := by ring
        field_simp
        rw [hu2]
        ring
      have hR_pos : 0 < R k := by
        dsimp only [R]
        positivity
      have hsqrt_rad : Real.sqrt (radius k - 1) = Real.sqrt (k - 1) * Real.sqrt (R k) := by
        rw [hrad, Real.sqrt_mul (by linarith)]
      have hu_fac : u k = Real.sqrt (k - 1) * Real.sqrt (k + 1) := by
        rw [u, show k ^ 2 - 1 = (k - 1) * (k + 1) by ring, Real.sqrt_mul (by linarith)]
      have hu3_fac : (u k) ^ 3 =
          (k - 1) * Real.sqrt (k - 1) * ((k + 1) * Real.sqrt (k + 1)) := by
        rw [hu_fac]
        calc
          (Real.sqrt (k - 1) * Real.sqrt (k + 1)) ^ 3
              = (Real.sqrt (k - 1)) ^ 2 * Real.sqrt (k - 1) *
                  ((Real.sqrt (k + 1)) ^ 2 * Real.sqrt (k + 1)) := by ring
          _ = (k - 1) * Real.sqrt (k - 1) * ((k + 1) * Real.sqrt (k + 1)) := by
              rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      have hs1 : Real.sqrt (k - 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have hs2 : Real.sqrt (k + 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have hk1 : k - 1 ≠ 0 := by linarith
      have hk2 : k + 1 ≠ 0 := by linarith
      rw [value_eq hk, hsqrt_rad, hrad]
      dsimp only [g]
      have hval_rew : Real.sqrt 2 / (u k) ^ 3 + 1 / (v k) ^ 3 =
          (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3) / (u k) ^ 3 := by
        field_simp
      rw [hval_rew, hu3_fac]
      field_simp
    refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
    have hu_cont : Continuous u := (continuous_pow 2 |>.sub continuous_const).sqrt
    have hv_cont : Continuous v :=
      ((continuous_const.mul (continuous_pow 2)).sub continuous_const).sqrt
    have hu1 : u 1 = 0 := by simp [u]
    have hv1 : v 1 = 1 := by norm_num [v]
    have hg_cont : ContinuousAt g 1 := by
      have hR_cont : ContinuousAt R 1 := by
        dsimp only [R]
        fun_prop (disch := norm_num [hu1, hv1])
      have hR1 : R 1 = 3 := by norm_num [R, hu1, hv1]
      dsimp only [g]
      fun_prop (disch := norm_num [hu1, hv1, hR1])
    have hg1 : g 1 = Real.sqrt 2 * (3 / 2) * Real.sqrt (3 / 2) := by
      have hR1 : R 1 = 3 := by norm_num [R, hu1, hv1]
      dsimp only [g]
      rw [hu1, hv1, hR1]
      have hsqrt32 : Real.sqrt (3 / 2) = Real.sqrt 3 / Real.sqrt 2 := by
        rw [Real.sqrt_div (by norm_num)]
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      rw [hsqrt32]
      norm_num
      field_simp
    rw [← hg1]
    exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  · let u1 : ℝ → ℝ := fun k => Real.sqrt (1 - k⁻¹ ^ 2)
    let v1 : ℝ → ℝ := fun k => Real.sqrt (2 - k⁻¹ ^ 2)
    let valPart : ℝ → ℝ := fun k => Real.sqrt 2 / (u1 k) ^ 3 + 1 / (v1 k) ^ 3
    let radPart : ℝ → ℝ := fun k =>
      1 + (Real.sqrt 2 / u1 k + 1 / v1 k) / (Real.sqrt 2 / (u1 k) ^ 3 + 1 / (v1 k) ^ 3)
    have hev : ∀ᶠ k : ℝ in atTop, value k * (radius k) ^ 2 = valPart k * (radPart k) ^ 2 := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with k hk
      have hk0 : 0 < k := by linarith
      have hk1 : k⁻¹ ^ 2 < 1 := by
        rw [inv_pow]
        exact inv_lt_one_of_one_lt₀ (by nlinarith)
      have hu1_pos : 0 < u1 k := Real.sqrt_pos.mpr (by linarith)
      have hv1_pos : 0 < v1 k := Real.sqrt_pos.mpr (by linarith)
      have hu_eq : u k = k * u1 k := by
        dsimp only [u1]
        rw [u, show k ^ 2 - 1 = k ^ 2 * (1 - k⁻¹ ^ 2) by field_simp,
          Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk0.le]
      have hv_eq : v k = k * v1 k := by
        dsimp only [v1]
        rw [v, show 2 * k ^ 2 - 1 = k ^ 2 * (2 - k⁻¹ ^ 2) by field_simp,
          Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk0.le]
      have hden1 : Real.sqrt 2 / (u1 k) ^ 3 + 1 / (v1 k) ^ 3 ≠ 0 := by positivity
      have hden2 : Real.sqrt 2 / (u k) ^ 3 + 1 / (v k) ^ 3 ≠ 0 := by
        rw [hu_eq, hv_eq]
        positivity
      rw [value_eq hk, radius, hu_eq, hv_eq]
      dsimp only [valPart, radPart]
      field_simp
      ring
    refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
    have hu1_lim : Tendsto u1 atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℝ => 1 - k⁻¹ ^ 2) atTop (𝓝 (1 - 0 ^ 2)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.pow 2)
      simpa [u1] using h1.sqrt
    have hv1_lim : Tendsto v1 atTop (𝓝 (Real.sqrt 2)) := by
      have h2 : Tendsto (fun k : ℝ => 2 - k⁻¹ ^ 2) atTop (𝓝 (2 - 0 ^ 2)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.pow 2)
      simpa [v1] using h2.sqrt
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hden_ne : Real.sqrt 2 / (1 : ℝ) ^ 3 + 1 / (Real.sqrt 2) ^ 3 ≠ 0 := by positivity
    have hval_lim : Tendsto valPart atTop
        (𝓝 (Real.sqrt 2 / (1 : ℝ) ^ 3 + 1 / (Real.sqrt 2) ^ 3)) :=
      (tendsto_const_nhds.div (hu1_lim.pow 3) (by norm_num)).add
        (tendsto_const_nhds.div (hv1_lim.pow 3) (pow_ne_zero 3 h2ne))
    have hrad_lim : Tendsto radPart atTop
        (𝓝 (1 + (Real.sqrt 2 / 1 + 1 / Real.sqrt 2) /
          (Real.sqrt 2 / (1 : ℝ) ^ 3 + 1 / (Real.sqrt 2) ^ 3))) :=
      tendsto_const_nhds.add
        (((tendsto_const_nhds.div hu1_lim one_ne_zero).add
          (tendsto_const_nhds.div hv1_lim h2ne)).div
          ((tendsto_const_nhds.div (hu1_lim.pow 3) (by norm_num)).add
            (tendsto_const_nhds.div (hv1_lim.pow 3) (pow_ne_zero 3 h2ne)))
          hden_ne)
    have hlim : (Real.sqrt 2 / (1 : ℝ) ^ 3 + 1 / (Real.sqrt 2) ^ 3) *
        (1 + (Real.sqrt 2 / 1 + 1 / Real.sqrt 2) /
          (Real.sqrt 2 / (1 : ℝ) ^ 3 + 1 / (Real.sqrt 2) ^ 3)) ^ 2 =
        121 / (10 * Real.sqrt 2) := by
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hs3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
        calc
          (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
          _ = 2 * Real.sqrt 2 := by rw [hs2]
      rw [hs3]
      field_simp
      rw [hs2]
      ring
    rw [← hlim]
    exact hval_lim.mul (hrad_lim.pow 2)
