import OMAStatements.S_mo_492908
import Mathlib

open Complex in
theorem YcB (t : ℝ) (s : ℂ) : OMA.S_mo_492908.cBoundary t s = -I * s := by
  have hn1 : ‖OMA.S_mo_492908.normal t‖ = 1 := by
    unfold OMA.S_mo_492908.normal; exact Complex.norm_exp_ofReal_mul_I t
  have hn : (starRingEnd ℂ) (OMA.S_mo_492908.normal t) * OMA.S_mo_492908.normal t = 1 := by
    rw [Complex.conj_mul', hn1]; simp
  simp only [OMA.S_mo_492908.cBoundary, OMA.S_mo_492908.cliff, OMA.S_mo_492908.tangent]
  linear_combination (-I * s) * hn

open Complex in
theorem Ydirac (ψ : ℝ → ℂ) (t : ℝ) : OMA.S_mo_492908.spinConnection ψ t = deriv ψ t + I * ψ t / 2 ∧
    OMA.S_mo_492908.dirac ψ t = -I * deriv ψ t + ψ t / 2 := by
  have h1 : OMA.S_mo_492908.spinConnection ψ t = deriv ψ t + I * ψ t / 2 := by
    simp only [OMA.S_mo_492908.spinConnection, YcB]; ring
  refine ⟨h1, ?_⟩
  simp only [OMA.S_mo_492908.dirac, YcB, h1]
  linear_combination (-(ψ t) / 2) * Complex.I_sq

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_492908.main := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    intro t; simpa using (hasDerivAt_id t).ofReal_comp
  have hnor : ∀ t : ℝ, HasDerivAt OMA.S_mo_492908.normal (OMA.S_mo_492908.tangent t) t := by
    intro t
    have := ((h1 t).mul_const I).cexp
    refine this.congr_deriv ?_
    simp only [OMA.S_mo_492908.tangent, OMA.S_mo_492908.normal]; ring
  have htan : ∀ t : ℝ, HasDerivAt OMA.S_mo_492908.tangent (I * OMA.S_mo_492908.tangent t) t := by
    intro t
    have := (hnor t).const_mul I
    exact this
  refine ⟨fun t => ⟨hnor t, ?_, fun a b hb => ?_⟩, Ydirac, fun f t hf => ?_, fun t => ?_⟩
  · unfold OMA.S_mo_492908.normal; exact Complex.norm_exp_ofReal_mul_I t
  · have hd : HasDerivAt (fun u => (b u : ℂ) * OMA.S_mo_492908.tangent u)
        (↑(deriv b t) * OMA.S_mo_492908.tangent t + ↑(b t) * (I * OMA.S_mo_492908.tangent t)) t :=
      (hb.hasDerivAt.ofReal_comp).mul (htan t)
    rw [hd.deriv]
    simp only [OMA.S_mo_492908.tangent]
    push_cast
    linear_combination (↑a * ↑(b t) * OMA.S_mo_492908.normal t) * Complex.I_sq
  · have hfr : HasDerivAt OMA.S_mo_492908.frame (OMA.S_mo_492908.frame t * (-1 * I / 2)) t := by
      have := (((h1 t).neg.mul_const I).div_const 2).cexp
      exact this
    have hd : HasDerivAt (fun u => OMA.S_mo_492908.frame u * f u)
        (OMA.S_mo_492908.frame t * (-1 * I / 2) * f t + OMA.S_mo_492908.frame t * deriv f t) t :=
      hfr.mul hf.hasDerivAt
    rw [(Ydirac _ t).2, hd.deriv]
    linear_combination (OMA.S_mo_492908.frame t * f t / 2) * Complex.I_sq
  · unfold OMA.S_mo_492908.frame
    rw [show -((↑(t + 2 * Real.pi) : ℂ)) * I / 2 = -(↑t) * I / 2 + -(↑Real.pi * I) by
      push_cast; ring]
    rw [Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
