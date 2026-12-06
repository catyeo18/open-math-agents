import OMAStatements.S_mo_316712
import Mathlib

/-!
The integrand is the derivative of `y ↦ exp (2 R y) (1 + l y)² / 2`, so the integral is
`(exp (2 R) (1 + l)² - 1) / 2` by the fundamental theorem of calculus. The equivalence is then
the zero-product property.
-/

theorem OMA.solution : type_of% @OMA.S_mo_316712.main := by
  intro R l θ
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => Real.exp (2*R*y) * ((1+l*y)*(1+l*y)) / 2)
      (Real.exp (2*R*y) * (R*(1+l*y)^2 + l*(1+l*y))) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => 2*R*y) (2*R*1) y := (hasDerivAt_id' y).const_mul (2*R)
    have h2 : HasDerivAt (fun y : ℝ => 1 + l*y) (l*1) y :=
      ((hasDerivAt_id' y).const_mul l).const_add 1
    have h3 := (h1.exp.mul (h2.mul h2)).div_const 2
    exact h3.congr_deriv (by simp only [Pi.mul_apply]; ring)
  have hI : (∫ y in (0:ℝ)..1, Real.exp (2*R*y) * (R*(1+l*y)^2 + l*(1+l*y))) =
      (Real.exp (2*R)*(1+l)^2 - 1)/2 := by
    have e0 : Real.exp (2*R*0) = 1 := by rw [mul_zero, Real.exp_zero]
    have e1 : 2*R*1 = 2*R := mul_one _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((by fun_prop : Continuous fun y : ℝ =>
        Real.exp (2*R*y) * (R*(1+l*y)^2 + l*(1+l*y))).intervalIntegrable 0 1)]
    show Real.exp (2*R*1) * ((1+l*1)*(1+l*1)) / 2 - Real.exp (2*R*0) * ((1+l*0)*(1+l*0)) / 2 = _
    rw [e0, e1]
    ring
  intro B
  have hB : B = θ * (Real.exp (2*R)*(1+l)^2 - 1)/2 := by
    show θ * (∫ y in (0:ℝ)..1, Real.exp (2*R*y) * (R*(1+l*y)^2 + l*(1+l*y))) = _
    rw [hI]
    ring
  refine ⟨hB, ?_⟩
  rw [hB]
  constructor
  · intro h
    have h' : θ * (Real.exp (2*R)*(1+l)^2 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · rw [h, zero_mul, zero_div]
    · rw [h, sub_self, mul_zero, zero_div]
