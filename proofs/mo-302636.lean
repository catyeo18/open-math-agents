import OMAStatements.S_mo_302636
import Mathlib

open OMA.S_mo_302636

theorem OMA.solution : type_of% @OMA.S_mo_302636.main := by
  intro T hT
  have hofReal (y : ℝ) : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y := by
    simpa [Complex.real_smul] using (hasDerivAt_id y).smul_const (1 : ℂ)
  have hspace (b : ℂ) (y : ℝ) :
      HasDerivAt (fun z : ℝ => Complex.exp (Complex.I * ((z : ℂ) - b)))
        (Complex.I * Complex.exp (Complex.I * ((y : ℂ) - b))) y := by
    convert (((hofReal y).sub_const b).const_mul Complex.I).cexp using 1 <;> ring
  have htime (c d : ℂ) (s : ℝ) :
      HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (c - d * (u : ℂ))))
        ((-Complex.I * d) * Complex.exp (Complex.I * (c - d * (s : ℂ)))) s := by
    convert (((hasDerivAt_const s c).sub ((hofReal s).const_mul d)).const_mul
      Complex.I).cexp using 1
    · funext u
      apply congrArg Complex.exp
      simp only [Pi.sub_apply]
    · simp only [Pi.sub_apply]
      ring
  have h0x (t y : ℝ) :
      HasDerivAt (fun z : ℝ => f0 z t) (Complex.I * f0 y t) y := by
    simpa only [f0] using hspace (t : ℂ) y
  have h1x (t y : ℝ) :
      HasDerivAt (fun z : ℝ => f1 T z t) (Complex.I * f1 T y t) y := by
    simpa only [f1] using
      hspace (((1 + 2 * Real.pi / T : ℝ) : ℂ) * (t : ℂ)) y
  have h0t (x s : ℝ) :
      HasDerivAt (fun u : ℝ => f0 x u) ((-Complex.I) * f0 x s) s := by
    simpa only [f0, one_mul, mul_one] using htime (x : ℂ) 1 s
  have h1t (x s : ℝ) :
      HasDerivAt (fun u : ℝ => f1 T x u)
        ((-Complex.I * ((1 + 2 * Real.pi / T : ℝ) : ℂ)) * f1 T x s) s := by
    simpa only [f1] using
      htime (x : ℂ) ((1 + 2 * Real.pi / T : ℝ) : ℂ) s
  have h0xx (t : ℝ) :
      (fun y : ℝ => deriv (fun z : ℝ => f0 z t) y) =
        (fun y : ℝ => Complex.I * f0 y t) := by
    funext y
    exact (h0x t y).deriv
  have h1xx (t : ℝ) :
      (fun y : ℝ => deriv (fun z : ℝ => f1 T z t) y) =
        (fun y : ℝ => Complex.I * f1 T y t) := by
    funext y
    exact (h1x t y).deriv
  have hI0 (z : ℂ) : Complex.I * (Complex.I * z) = -z := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hI1 (z : ℂ) : Complex.I * (-Complex.I * z) = z := by
    calc
      Complex.I * (-Complex.I * z) = -(Complex.I * Complex.I) * z := by ring
      _ = z := by rw [Complex.I_mul_I]; ring
  have hId (d z : ℂ) :
      Complex.I * ((-Complex.I * d) * z) = d * z := by
    calc
      Complex.I * ((-Complex.I * d) * z) =
          -(Complex.I * Complex.I) * d * z := by ring
      _ = d * z := by rw [Complex.I_mul_I]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x t
    rw [h0xx t, ((h0x t x).const_mul Complex.I).deriv, (h0t x t).deriv, hI0, hI1]
    simp [g0]
  · intro x t
    rw [h1xx t, ((h1x t x).const_mul Complex.I).deriv, (h1t x t).deriv, hI0, hId]
    simp only [g1]
    push_cast
    ring
  · intro x
    simp [f0, f1]
  · intro x
    have hreal : (1 + 2 * Real.pi / T) * T = T + 2 * Real.pi := by
      field_simp [ne_of_gt hT] <;> ring
    have hcast :
        (((1 + 2 * Real.pi / T : ℝ) : ℂ) * (T : ℂ)) =
          (T : ℂ) + 2 * (Real.pi : ℂ) := by
      exact_mod_cast hreal
    have harg :
        Complex.I *
            ((x : ℂ) - ((1 + 2 * Real.pi / T : ℝ) : ℂ) * (T : ℂ)) =
          Complex.I * ((x : ℂ) - (T : ℂ)) -
            2 * (Real.pi : ℂ) * Complex.I := by
      rw [hcast]
      ring
    unfold f0 f1
    rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  · intro h
    have hv : (0 : ℝ) = 2 * Real.pi / T := by
      have hval := congrFun h 0
      simpa [g0, g1] using hval
    have hpos : 0 < 2 * Real.pi / T := by
      exact div_pos (by positivity) hT
    linarith
