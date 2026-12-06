import OMAStatements.S_mo_37806
import Mathlib

/-!
The statement is false. Take u(x,y) = φ(x) ψ(y) with φ a bump equal to 1 at 1 and 0 at 0, and ψ a
bump equal to 1 on [0,1] and 0 on [2,3]. By the fundamental theorem of calculus,
gx u 0 j = (φ 1 - φ 0) ∫_j^{j+1} ψ, which is 1 for j = 0 and 0 for j = 2. On the other hand,
the squares (0,j) and (0,j+1) share the points (0,j+1) and (1,j+1), and comparing the two affine
formulas for v at these points gives gx u 0 j = gx u 0 (j+1).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37806.main) := by
  intro H
  let φ : ContDiffBump (1 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ψ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hφd : Differentiable ℝ φ := (φ.contDiff (n := 1)).differentiable one_ne_zero
  have hφc : Continuous (deriv φ) := (φ.contDiff (n := 1)).continuous_deriv le_rfl
  have hφ1 : φ 1 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  have hφ0 : φ 0 = 0 := by
    apply φ.zero_of_le_dist
    show (1 : ℝ) ≤ dist (0 : ℝ) 1
    rw [Real.dist_eq]
    norm_num
  have hψ1 : Set.EqOn (fun y => ψ y) (fun _ => (1 : ℝ)) (Set.uIcc 0 1) := by
    intro y hy
    rw [Set.uIcc_of_le zero_le_one] at hy
    apply ψ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    show |y - 1 / 2| ≤ 1 / 2
    exact abs_sub_le_iff.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hψ0 : Set.EqOn (fun y => ψ y) (fun _ => (0 : ℝ)) (Set.uIcc 2 (2 + 1)) := by
    intro y hy
    rw [Set.uIcc_of_le (by norm_num)] at hy
    apply ψ.zero_of_le_dist
    rw [Real.dist_eq]
    show (1 : ℝ) ≤ |y - 1 / 2|
    exact le_abs.2 (Or.inl (by linarith [hy.1]))
  let u : ℝ × ℝ → ℝ := fun p => φ p.1 * ψ p.2
  have hu : ContDiff ℝ (⊤ : ℕ∞) u :=
    (φ.contDiff.comp contDiff_fst).mul (ψ.contDiff.comp contDiff_snd)
  have hc : HasCompactSupport u := by
    apply HasCompactSupport.intro ((isCompact_closedBall (1 : ℝ) 1).prod
      (isCompact_closedBall (1 / 2 : ℝ) 1))
    intro p hp
    rw [Set.mem_prod, not_and_or, Metric.mem_closedBall, Metric.mem_closedBall, not_le,
      not_le] at hp
    show φ p.1 * ψ p.2 = 0
    rcases hp with hp | hp
    · rw [φ.zero_of_le_dist hp.le, zero_mul]
    · rw [ψ.zero_of_le_dist hp.le, mul_zero]
  have hin : ∀ a y : ℝ, ∫ x in a..a + 1, deriv (fun t => u (t, y)) x = (φ (a + 1) - φ a) * ψ y := by
    intro a y
    have hd : ∀ x, deriv (fun t => u (t, y)) x = deriv φ x * ψ y :=
      fun x => deriv_mul_const (hφd x) (ψ y)
    simp only [hd]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_deriv_eq_sub (fun x _ => hφd x) (hφc.intervalIntegrable _ _)]
  have hgx : ∀ j : ℤ, OMA.S_mo_37806.gx u 0 j = ∫ y in (j : ℝ)..(j : ℝ) + 1, ψ y := by
    intro j
    simp only [OMA.S_mo_37806.gx, hin]
    simp only [Int.cast_zero, zero_add, hφ1, hφ0, sub_zero, one_mul]
  have h0 : OMA.S_mo_37806.gx u 0 0 = 1 := by
    rw [hgx, Int.cast_zero, zero_add, intervalIntegral.integral_congr hψ1]
    simp
  have h2 : OMA.S_mo_37806.gx u 0 (1 + 1) = 0 := by
    rw [hgx, show (((1 + 1 : ℤ)) : ℝ) = 2 by norm_num, intervalIntegral.integral_congr hψ0]
    simp
  obtain ⟨v, -, c, hv⟩ := H u hu hc
  have hstep : ∀ j : ℤ, OMA.S_mo_37806.gx u 0 j = OMA.S_mo_37806.gx u 0 (j + 1) := by
    intro j
    have e1 := hv 0 j 0 ((j : ℝ) + 1) ⟨by simp, by simp⟩ ⟨by linarith, le_refl _⟩
    have e3 := hv 0 j 1 ((j : ℝ) + 1) ⟨by simp, by simp⟩ ⟨by linarith, le_refl _⟩
    have e2 := hv 0 (j + 1) 0 ((j : ℝ) + 1) ⟨by simp, by simp⟩
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    have e4 := hv 0 (j + 1) 1 ((j : ℝ) + 1) ⟨by simp, by simp⟩
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    linear_combination e4 - e2 - e3 + e1
  have := (hstep 0).trans (hstep 1)
  rw [h0, h2] at this
  exact one_ne_zero this
