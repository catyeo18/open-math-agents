import OMAStatements.S_mo_337573
import Mathlib

open OMA.S_mo_337573

theorem OMA.solution : type_of% @OMA.S_mo_337573.main := by
  intro ψ lam hlam hψC hψ0 hψ_nonneg hψ'_nonneg s1 s2 ξ1 ξ2 hs1 hs2 hξ1 hξ2
  let D : ℝ → ℝ := fun t => ξ1 t * ξ1 t - ξ2 t * ξ2 t
  have hD_has : ∀ t, HasDerivAt D
      (2 * Real.log lam *
        (ψ (r2 s1 s2 t) * ((ξ1 t)^2 + (ξ2 t)^2) +
         2 * deriv ψ (r2 s1 s2 t) * (s1 t * ξ1 t + s2 t * ξ2 t)^2)) t := by
    intro t
    let A : ℝ := ψ (r2 s1 s2 t)
    let B : ℝ := deriv ψ (r2 s1 s2 t)
    let L : ℝ := Real.log lam
    let c : ℝ := s1 t
    let d : ℝ := s2 t
    have h1' : HasDerivAt ξ1
        (L * (ξ1 t * (A + 2 * c^2 * B) + 2 * c * d * ξ2 t * B)) t := by
      simpa [A, B, L, c, d] using hξ1 t
    have h2' : HasDerivAt ξ2
        (-(L) * (2 * c * d * ξ1 t * B + ξ2 t * (A + 2 * d^2 * B))) t := by
      simpa [A, B, L, c, d] using hξ2 t
    have hmain : HasDerivAt (fun t => ξ1 t * ξ1 t - ξ2 t * ξ2 t)
        (2 * L * (A * ((ξ1 t)^2 + (ξ2 t)^2) +
          2 * B * (c * ξ1 t + d * ξ2 t)^2)) t := by
      have h := (h1'.mul h1').sub (h2'.mul h2')
      ring_nf at h ⊢
      exact h
    dsimp [D]
    simpa [A, B, L, c, d] using hmain
  have hD_diff : Differentiable ℝ D := by
    exact fun t => (hD_has t).differentiableAt
  have hD_nonneg : ∀ t, 0 ≤ deriv D t := by
    intro t
    have hderiv : deriv D t =
        2 * Real.log lam *
          (ψ (r2 s1 s2 t) * ((ξ1 t)^2 + (ξ2 t)^2) +
           2 * deriv ψ (r2 s1 s2 t) * (s1 t * ξ1 t + s2 t * ξ2 t)^2) :=
      (hD_has t).deriv
    rw [hderiv]
    have hL : 0 ≤ Real.log lam := le_of_lt (Real.log_pos hlam)
    have hA : 0 ≤ ψ (r2 s1 s2 t) := hψ_nonneg _
    have hB : 0 ≤ deriv ψ (r2 s1 s2 t) := hψ'_nonneg _
    have hsq1 : 0 ≤ (ξ1 t)^2 + (ξ2 t)^2 := by
      nlinarith [sq_nonneg (ξ1 t), sq_nonneg (ξ2 t)]
    have hsq2 : 0 ≤ (s1 t * ξ1 t + s2 t * ξ2 t)^2 := sq_nonneg _
    have hinner : 0 ≤ ψ (r2 s1 s2 t) * ((ξ1 t)^2 + (ξ2 t)^2) +
        2 * deriv ψ (r2 s1 s2 t) * (s1 t * ξ1 t + s2 t * ξ2 t)^2 := by
      apply add_nonneg
      · exact mul_nonneg hA hsq1
      · have h2B : 0 ≤ 2 * deriv ψ (r2 s1 s2 t) := by nlinarith [hB]
        exact mul_nonneg h2B hsq2
    have h2L : 0 ≤ 2 * Real.log lam := by nlinarith [hL]
    exact mul_nonneg h2L hinner
  have hmono : Monotone D := monotone_of_deriv_nonneg hD_diff hD_nonneg
  constructor
  · intro h0 t ht
    have hD0 : 0 ≤ D 0 := by
      have hsq : (ξ2 0)^2 ≤ (ξ1 0)^2 := sq_le_sq.mpr h0
      dsimp [D]
      nlinarith
    have hDt : 0 ≤ D t := le_trans hD0 (hmono ht)
    have hsq : (ξ2 t)^2 ≤ (ξ1 t)^2 := by
      dsimp [D] at hDt
      nlinarith
    exact sq_le_sq.mp hsq
  · intro h0 t ht
    have hD0 : D 0 ≤ 0 := by
      have hsq : (ξ1 0)^2 ≤ (ξ2 0)^2 := sq_le_sq.mpr h0
      dsimp [D]
      nlinarith
    have hDt : D t ≤ 0 := le_trans (hmono ht) hD0
    have hsq : (ξ1 t)^2 ≤ (ξ2 t)^2 := by
      dsimp [D] at hDt
      nlinarith
    exact sq_le_sq.mp hsq
