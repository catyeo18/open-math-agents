import OMAStatements.S_mo_358769
import Mathlib

open Complex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358769.main) := by
  intro h
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => cexp (w / 2)) {w | w.re < 0} :=
    ((differentiable_id.div_const 2).cexp).differentiableOn
  have hper : ∀ w : ℂ, w.re < 0 → cexp ((w + 2 * (Real.pi : ℂ) * I) / 2) =
      cexp ((1/2 : ℂ) * (2 * (Real.pi : ℂ) * I)) * cexp (w / 2) := by
    intro w _; rw [← Complex.exp_add]; ring_nf
  obtain ⟨f, m, r, -, hr, -, hf⟩ := (h (1/2) _ hdiff hper).1
    ⟨fun _ => 1, 1, analyticAt_const.meromorphicAt, one_pos, le_rfl,
      fun w _ => by simp only [mul_one]; ring_nf⟩
  set w0 : ℂ := ((Real.log r - 1 : ℝ) : ℂ) with hw0
  have hn0 : ‖cexp w0‖ < r := by
    rw [Complex.norm_exp, hw0, Complex.ofReal_re]
    calc Real.exp (Real.log r - 1) < Real.exp (Real.log r) := Real.exp_lt_exp.2 (by linarith)
      _ = r := Real.exp_log hr
  have he : cexp (w0 + 2 * (Real.pi : ℂ) * I) = cexp w0 := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h1 := hf w0 hn0
  have h2 := hf (w0 + 2 * (Real.pi : ℂ) * I) (by rw [he]; exact hn0)
  rw [he, ← h1] at h2
  have h3 : cexp ((w0 + 2 * (Real.pi : ℂ) * I) / 2) = - cexp (w0 / 2) := by
    rw [show (w0 + 2 * (Real.pi : ℂ) * I) / 2 = w0 / 2 + Real.pi * I by ring, Complex.exp_add,
      Complex.exp_pi_mul_I]; ring
  rw [h3] at h2
  have : cexp (w0 / 2) = 0 := by linear_combination -h2 / 2
  exact Complex.exp_ne_zero _ this
