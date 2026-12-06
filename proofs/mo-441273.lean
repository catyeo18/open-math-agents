import OMAStatements.S_mo_441273
import Mathlib

/-!
The statement is false. Take `Y = 1`, `S = Real.smoothTransition`, `B u = S u * S (1 - u)`
(a bump supported in `[0, 1]`) and `w v t = S (v + 1 - t) + sin v * B (v + 1 - t)`.
The boundary conditions hold, and the `t`-derivatives are translates of the derivatives of
`S` and `B`, which are bounded (continuous on `[0, 1]`, constant outside). But with
`t = v + 1/2` the `v`-derivative is `S'(1/2) + cos v * B(1/2) + sin v * B'(1/2)`, which equals
`S'(1/2) + B(1/2)` at `v = 2πN` and `S'(1/2) - B(1/2)` at `v = 2πN + π`; both cannot be
`O(1/v)` since `B(1/2) > 0`.
-/

open scoped ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441273.main) := by
  intro h
  obtain ⟨S, hS0, hS1, hSc, hSpos⟩ : ∃ S : ℝ → ℝ, (∀ x, x ≤ 0 → S x = 0) ∧
      (∀ x, 1 ≤ x → S x = 1) ∧ ContDiff ℝ ∞ S ∧ 0 < S (1/2) :=
    ⟨Real.smoothTransition, fun _ hx => Real.smoothTransition.zero_of_nonpos hx,
      fun _ hx => Real.smoothTransition.one_of_one_le hx, Real.smoothTransition.contDiff,
      Real.smoothTransition.pos_of_pos (by norm_num)⟩
  have hBc : ContDiff ℝ ∞ (fun u => S u * S (1 - u)) := by fun_prop
  have hSd : Differentiable ℝ S := hSc.differentiable (by simp)
  have hBd : Differentiable ℝ (fun u => S u * S (1 - u)) := hBc.differentiable (by simp)
  have hgen : ∀ F : ℝ → ℝ, ContDiff ℝ ∞ F → ∀ a b : ℝ, (∀ x, x ≤ 0 → F x = a) →
      (∀ x, 1 ≤ x → F x = b) → ∀ n : ℕ, ∃ M, ∀ x, ‖iteratedDeriv n F x‖ ≤ M := by
    intro F hF a b ha hb n
    have hc : Continuous (iteratedDeriv n F) :=
      ContDiff.continuous_iteratedDeriv' n (contDiff_infty.1 hF n)
    obtain ⟨M0, hM0⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0:ℝ) 1) hc.continuousOn
    have hM0n : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0 ⟨le_rfl, zero_le_one⟩)
    refine ⟨M0 + |a| + |b|, fun x => ?_⟩
    rcases lt_or_ge x 0 with hx | hx
    · have e : iteratedDeriv n F x = iteratedDeriv n (fun _ => a) x :=
        Filter.EventuallyEq.iteratedDeriv_eq n (by
          filter_upwards [Iio_mem_nhds hx] with y hy
          exact ha y (le_of_lt hy))
      rw [e, iteratedDeriv_const]
      split_ifs
      · rw [Real.norm_eq_abs]
        linarith [abs_nonneg b]
      · rw [norm_zero]
        linarith [abs_nonneg a, abs_nonneg b]
    · rcases le_or_gt x 1 with hx1 | hx1
      · exact (hM0 x ⟨hx, hx1⟩).trans (by linarith [abs_nonneg a, abs_nonneg b])
      · have e : iteratedDeriv n F x = iteratedDeriv n (fun _ => b) x :=
          Filter.EventuallyEq.iteratedDeriv_eq n (by
            filter_upwards [Ioi_mem_nhds hx1] with y hy
            exact hb y (le_of_lt hy))
        rw [e, iteratedDeriv_const]
        split_ifs
        · rw [Real.norm_eq_abs]
          linarith [abs_nonneg a]
        · rw [norm_zero]
          linarith [abs_nonneg a, abs_nonneg b]
  have hcut : OMA.S_mo_441273.Cutoff 1
      (fun v t => S (v + 1 - t) + Real.sin v * (S (v + 1 - t) * S (1 - (v + 1 - t)))) := by
    unfold OMA.S_mo_441273.Cutoff
    refine ⟨fun v => ?_, fun t => ?_, fun v t h1 h2 => ?_, fun v t h1 => ?_, fun n => ?_⟩
    · show ContDiff ℝ ∞
        (fun t => S (v + 1 - t) + Real.sin v * (S (v + 1 - t) * S (1 - (v + 1 - t))))
      fun_prop
    · show ContDiff ℝ ∞
        (fun v => S (v + 1 - t) + Real.sin v * (S (v + 1 - t) * S (1 - (v + 1 - t))))
      fun_prop
    · show S (v + 1 - t) + Real.sin v * (S (v + 1 - t) * S (1 - (v + 1 - t))) = 1
      rw [hS1 (v + 1 - t) (by linarith), hS0 (1 - (v + 1 - t)) (by linarith)]
      ring
    · show S (v + 1 - t) + Real.sin v * (S (v + 1 - t) * S (1 - (v + 1 - t))) = 0
      rw [hS0 (v + 1 - t) (by linarith)]
      ring
    · obtain ⟨M1, hM1⟩ := hgen S hSc 0 1 hS0 hS1 n
      obtain ⟨M2, hM2⟩ := hgen (fun u => S u * S (1 - u)) hBc 0 0
        (fun x hx => by simp [hS0 x hx]) (fun x hx => by simp [hS0 (1 - x) (by linarith)]) n
      have hM1n : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0)
      have hM2n : 0 ≤ M2 := (norm_nonneg _).trans (hM2 0)
      refine ⟨M1 + M2 + 1, by linarith, fun v t => ?_⟩
      rw [one_pow, div_one]
      have key : iteratedDeriv n
          (fun z => S (v + 1 - z) + Real.sin v * (S (v + 1 - z) * S (1 - (v + 1 - z)))) t
          = (-1:ℝ) ^ n • iteratedDeriv n (fun u => S u + Real.sin v * (S u * S (1 - u)))
            (v + 1 - t) :=
        congrFun (iteratedDeriv_comp_const_sub n
          (fun u => S u + Real.sin v * (S u * S (1 - u))) (v + 1)) t
      show ‖iteratedDeriv n
          (fun z => S (v + 1 - z) + Real.sin v * (S (v + 1 - z) * S (1 - (v + 1 - z)))) t‖ ≤ _
      rw [key, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have e2 : (fun u => S u + Real.sin v * (S u * S (1 - u)))
          = S + fun u => Real.sin v * (S u * S (1 - u)) := rfl
      have hgc : ContDiff ℝ ∞ (fun u => Real.sin v * (S u * S (1 - u))) := by fun_prop
      rw [e2, iteratedDeriv_add ((contDiff_infty.1 hSc n).contDiffAt)
        ((contDiff_infty.1 hgc n).contDiffAt), iteratedDeriv_const_mul_field]
      calc _ ≤ ‖iteratedDeriv n S (v + 1 - t)‖
            + ‖Real.sin v * iteratedDeriv n (fun u => S u * S (1 - u)) (v + 1 - t)‖ :=
            norm_add_le _ _
        _ = ‖iteratedDeriv n S (v + 1 - t)‖
            + ‖Real.sin v‖ * ‖iteratedDeriv n (fun u => S u * S (1 - u)) (v + 1 - t)‖ := by
            rw [norm_mul]
        _ ≤ M1 + 1 * M2 := add_le_add (hM1 _)
            (mul_le_mul (by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one v) (hM2 _)
              (norm_nonneg _) zero_le_one)
        _ ≤ M1 + M2 + 1 := by linarith
  have hderiv : ∀ v t : ℝ,
      deriv (fun x => S (x + 1 - t) + Real.sin x * (S (x + 1 - t) * S (1 - (x + 1 - t)))) v
        = deriv S (v + 1 - t) + (Real.cos v * (S (v + 1 - t) * S (1 - (v + 1 - t)))
          + Real.sin v * deriv (fun u => S u * S (1 - u)) (v + 1 - t)) := by
    intro v t
    have hl : HasDerivAt (fun x : ℝ => x + 1 - t) 1 v :=
      ((hasDerivAt_id' v).add_const 1).sub_const t
    have hSl := (hSd (v + 1 - t)).hasDerivAt.comp v hl
    have hBl := (hBd (v + 1 - t)).hasDerivAt.comp v hl
    have h2 : HasDerivAt
        (fun x => S (x + 1 - t) + Real.sin x * (S (x + 1 - t) * S (1 - (x + 1 - t))))
        (deriv S (v + 1 - t) * 1 + (Real.cos v * (S (v + 1 - t) * S (1 - (v + 1 - t)))
          + Real.sin v * (deriv (fun u => S u * S (1 - u)) (v + 1 - t) * 1))) v :=
      hSl.add ((Real.hasDerivAt_sin v).mul hBl)
    rw [h2.deriv]
    ring
  obtain ⟨C, hC, hb⟩ := h 1 one_pos _ hcut
  have hb' : ∀ v t : ℝ, 1 < v →
      |deriv S (v + 1 - t) + (Real.cos v * (S (v + 1 - t) * S (1 - (v + 1 - t)))
          + Real.sin v * deriv (fun u => S u * S (1 - u)) (v + 1 - t))| ≤ C / v := by
    intro v t hv
    calc _ = ‖deriv (fun x => S (x + 1 - t)
            + Real.sin x * (S (x + 1 - t) * S (1 - (x + 1 - t)))) v‖ := by
          rw [hderiv v t, Real.norm_eq_abs]
      _ ≤ C / v := hb v t hv
  have hB0 : 0 < S (1/2) * S (1/2) := mul_pos hSpos hSpos
  have hq : 0 < C / (S (1/2) * S (1/2)) := div_pos hC hB0
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (S (1/2) * S (1/2)) + 1)
  have hpi := Real.pi_gt_three
  have hN1 : (1:ℝ) < N := by linarith
  have hv1 : 1 < (N:ℝ) * (2 * Real.pi) := by
    nlinarith [mul_pos (sub_pos.2 hN1) (sub_pos.2 hpi)]
  have hv2 : 1 < (N:ℝ) * (2 * Real.pi) + Real.pi := by linarith
  have hsin : Real.sin ((N:ℝ) * (2 * Real.pi)) = 0 :=
    (Real.sin_periodic.nat_mul_eq N).trans Real.sin_zero
  have e' : (1:ℝ) - 1/2 = 1/2 := by norm_num
  have h1 := hb' ((N:ℝ) * (2 * Real.pi)) ((N:ℝ) * (2 * Real.pi) + 1/2) hv1
  have e1 : (N:ℝ) * (2 * Real.pi) + 1 - ((N:ℝ) * (2 * Real.pi) + 1/2) = 1/2 := by ring
  rw [e1, e', Real.cos_nat_mul_two_pi, hsin] at h1
  have h2 := hb' ((N:ℝ) * (2 * Real.pi) + Real.pi)
    ((N:ℝ) * (2 * Real.pi) + Real.pi + 1/2) hv2
  have e2 : (N:ℝ) * (2 * Real.pi) + Real.pi + 1 - ((N:ℝ) * (2 * Real.pi) + Real.pi + 1/2)
      = 1/2 := by ring
  rw [e2, e', Real.cos_add_pi, Real.sin_add_pi, Real.cos_nat_mul_two_pi, hsin] at h2
  have hA1 := (abs_le.1 h1).2
  have hA2 := (abs_le.1 h2).1
  have hcv : C / ((N:ℝ) * (2 * Real.pi) + Real.pi) ≤ C / ((N:ℝ) * (2 * Real.pi)) :=
    div_le_div_of_nonneg_left hC.le (by linarith) (by linarith)
  have hle : S (1/2) * S (1/2) ≤ C / ((N:ℝ) * (2 * Real.pi)) := by linarith
  have hle' := (le_div_iff₀ (by linarith)).1 hle
  have hN' : C < N * (S (1/2) * S (1/2)) := by
    have := (div_lt_iff₀ hB0).1 (by linarith : C / (S (1/2) * S (1/2)) < N)
    linarith
  have hNpos : (0:ℝ) < N * (S (1/2) * S (1/2)) := mul_pos (by linarith) hB0
  nlinarith [mul_pos hNpos (by linarith : (0:ℝ) < 2 * Real.pi - 1)]
