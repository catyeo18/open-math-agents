import OMAStatements.S_mo_127336
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_127336.main) := by
  intro h
  have hd := h Set.univ (Set.Ioi 0) isOpen_univ isOpen_Ioi Real.exp Real.log
    (fun x _ => Real.exp_pos x) (fun _ _ => Set.mem_univ _)
    (fun x _ => Real.log_exp x) (fun x hx => Real.exp_log hx)
    Real.contDiff_exp.contDiffOn
    (Real.contDiffOn_log.mono (fun x hx => ne_of_gt hx)) Complex.I (by simp)
  set Φ := OMA.S_mo_127336.tangentChange Real.exp with hΦ
  have hD := hd.hasDerivAt
  set D := deriv Φ Complex.I
  -- real direction
  have l1 : HasDerivAt (fun t : ℝ => Φ (Complex.I + t)) D 0 := by
    have : HasDerivAt (fun w : ℂ => Φ (Complex.I + w)) D ((0 : ℝ) : ℂ) := by
      apply HasDerivAt.comp_const_add
      simpa using hD
    exact this.comp_ofReal
  have e1 : (fun t : ℝ => Φ (Complex.I + t)) = fun t : ℝ => (1 + Complex.I) * (Real.exp t : ℂ) := by
    funext t
    simp [hΦ, OMA.S_mo_127336.tangentChange, Real.deriv_exp]
    ring
  have l1' : HasDerivAt (fun t : ℝ => (1 + Complex.I) * (Real.exp t : ℂ)) (1 + Complex.I) 0 := by
    have := ((Real.hasDerivAt_exp 0).ofReal_comp).const_mul (1 + Complex.I)
    simpa using this
  rw [e1] at l1
  have hD1 : D = 1 + Complex.I := l1.unique l1'
  -- imaginary direction
  have l2 : HasDerivAt (fun t : ℝ => Φ (Complex.I + Complex.I * t)) (D * Complex.I) 0 := by
    have hlin : HasDerivAt (fun w : ℂ => Complex.I + Complex.I * w) Complex.I ((0 : ℝ) : ℂ) := by
      simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).const_mul Complex.I).const_add Complex.I
    have hD' : HasDerivAt Φ D (Complex.I + Complex.I * ((0 : ℝ) : ℂ)) := by simpa using hD
    exact (hD'.comp ((0 : ℝ) : ℂ) hlin).comp_ofReal
  have e2 : (fun t : ℝ => Φ (Complex.I + Complex.I * t)) =
      fun t : ℝ => 1 + Complex.I * ((1 + t : ℝ) : ℂ) := by
    funext t
    simp [hΦ, OMA.S_mo_127336.tangentChange, Real.deriv_exp]
  have l2' : HasDerivAt (fun t : ℝ => 1 + Complex.I * ((1 + t : ℝ) : ℂ)) Complex.I 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_add 1).ofReal_comp).const_mul Complex.I).const_add 1
    simpa using this
  rw [e2] at l2
  have hD2 : D * Complex.I = Complex.I := l2.unique l2'
  rw [hD1] at hD2
  have := congrArg Complex.re hD2
  simp at this
