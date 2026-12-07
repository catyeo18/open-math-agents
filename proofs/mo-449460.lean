import OMAStatements.S_mo_449460
import Mathlib

/-!
Proof of `mo-449460` (`OMA.S_mo_449460.main`).

Evaluates the functional integral `wave f g t x` over `C(ℝ, ℝ)` against the characteristic-ray
measure `rays = Measure.dirac rightRay + Measure.dirac leftRay`, yielding D'Alembert's formula,
and verifies the initial conditions and 1D wave equation for `f ∈ C²` and `g ∈ C¹`.
-/

namespace MO449460Proof

open MeasureTheory OMA.S_mo_449460

private lemma wave_eq_dalembert {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (t x : ℝ) :
    wave f g t x =
      (f (x + t) + (∫ y in (0 : ℝ)..(x + t), g y) +
        (f (x - t) - ∫ y in (0 : ℝ)..(x - t), g y)) / 2 := by
  unfold wave rays
  set F : Path → ℝ := fun p => f (x + p t) + p 1 * (∫ y in (0 : ℝ)..(x + p t), g y)
  have hG_cont : Continuous (fun u : ℝ => ∫ y in (0 : ℝ)..u, g y) :=
    intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) 0
  have hF_cont : Continuous F := by
    have ht : Continuous (fun p : Path => x + p t) :=
      continuous_const.add (continuous_eval_const t)
    have h1 : Continuous (fun p : Path => p 1) := continuous_eval_const 1
    exact (hf.comp ht).add (h1.mul (hG_cont.comp ht))
  have hIntR : Integrable F (Measure.dirac rightRay) :=
    integrable_dirac (by simp)
  have hIntL : Integrable F (Measure.dirac leftRay) :=
    integrable_dirac (by simp)
  rw [MeasureTheory.integral_add_measure hIntR hIntL,
    MeasureTheory.integral_dirac' F rightRay hF_cont.stronglyMeasurable,
    MeasureTheory.integral_dirac' F leftRay hF_cont.stronglyMeasurable]
  simp only [F, rightRay, leftRay, ContinuousMap.coe_mk, id_eq, ← sub_eq_add_neg]
  ring

private lemma hasDerivAt_primitive {g : ℝ → ℝ} (hg : Continuous g) (u : ℝ) :
    HasDerivAt (fun v : ℝ => ∫ y in (0 : ℝ)..v, g y) (g u) u :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 u)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

private lemma hasDerivAt_const_sub_id (x t : ℝ) :
    HasDerivAt (fun r : ℝ => x - r) (-1) t := by
  have h : HasDerivAt (fun r : ℝ => x - r) (0 - 1) t :=
    (hasDerivAt_const t x).sub (hasDerivAt_id' t)
  simpa using h

private lemma hasDerivAt_wave_t {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (x t : ℝ) :
    HasDerivAt (fun r => wave f g r x)
      ((deriv f (x + t) + g (x + t) - deriv f (x - t) + g (x - t)) / 2) t := by
  have hf_cont : Continuous f := hf.continuous
  have hg_cont : Continuous g := hg.continuous
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfun : (fun r => wave f g r x) =
      (fun r => (f (x + r) + (∫ y in (0 : ℝ)..(x + r), g y) +
        (f (x - r) - ∫ y in (0 : ℝ)..(x - r), g y)) / 2) := by
    ext r; exact wave_eq_dalembert hf_cont hg_cont r x
  rw [hfun]
  have hadd : HasDerivAt (fun r : ℝ => x + r) 1 t := (hasDerivAt_id' t).const_add x
  have hsub : HasDerivAt (fun r : ℝ => x - r) (-1) t := hasDerivAt_const_sub_id x t
  have h1 : HasDerivAt (fun r => f (x + r)) (deriv f (x + t) * 1) t :=
    HasDerivAt.comp t (hf_diff (x + t)).hasDerivAt hadd
  have h2 : HasDerivAt (fun r => ∫ y in (0 : ℝ)..(x + r), g y) (g (x + t) * 1) t :=
    HasDerivAt.comp t (hasDerivAt_primitive hg_cont (x + t)) hadd
  have h3 : HasDerivAt (fun r => f (x - r)) (deriv f (x - t) * (-1)) t :=
    HasDerivAt.comp t (hf_diff (x - t)).hasDerivAt hsub
  have h4 : HasDerivAt (fun r => ∫ y in (0 : ℝ)..(x - r), g y) (g (x - t) * (-1)) t :=
    HasDerivAt.comp t (hasDerivAt_primitive hg_cont (x - t)) hsub
  have htot := ((h1.add h2).add (h3.sub h4)).div_const 2
  have heq : (deriv f (x + t) * 1 + g (x + t) * 1 +
      (deriv f (x - t) * (-1) - g (x - t) * (-1))) / 2 =
      (deriv f (x + t) + g (x + t) - deriv f (x - t) + g (x - t)) / 2 := by ring
  rwa [heq] at htot

private lemma hasDerivAt_wave_x {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (t x : ℝ) :
    HasDerivAt (fun y => wave f g t y)
      ((deriv f (x + t) + g (x + t) + deriv f (x - t) - g (x - t)) / 2) x := by
  have hf_cont : Continuous f := hf.continuous
  have hg_cont : Continuous g := hg.continuous
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfun : (fun y => wave f g t y) =
      (fun y => (f (y + t) + (∫ z in (0 : ℝ)..(y + t), g z) +
        (f (y - t) - ∫ z in (0 : ℝ)..(y - t), g z)) / 2) := by
    ext y; exact wave_eq_dalembert hf_cont hg_cont t y
  rw [hfun]
  have hadd : HasDerivAt (fun y : ℝ => y + t) 1 x := (hasDerivAt_id' x).add_const t
  have hsub : HasDerivAt (fun y : ℝ => y - t) 1 x := (hasDerivAt_id' x).sub_const t
  have h1 : HasDerivAt (fun y => f (y + t)) (deriv f (x + t) * 1) x :=
    HasDerivAt.comp x (hf_diff (x + t)).hasDerivAt hadd
  have h2 : HasDerivAt (fun y => ∫ z in (0 : ℝ)..(y + t), g z) (g (x + t) * 1) x := by
    simpa only [Function.comp_def] using
      HasDerivAt.comp x (hasDerivAt_primitive hg_cont (x + t)) hadd
  have h3 : HasDerivAt (fun y => f (y - t)) (deriv f (x - t) * 1) x :=
    HasDerivAt.comp x (hf_diff (x - t)).hasDerivAt hsub
  have h4 : HasDerivAt (fun y => ∫ z in (0 : ℝ)..(y - t), g z) (g (x - t) * 1) x := by
    simpa only [Function.comp_def] using
      HasDerivAt.comp x (hasDerivAt_primitive hg_cont (x - t)) hsub
  have htot := ((h1.add h2).add (h3.sub h4)).div_const 2
  have heq : (deriv f (x + t) * 1 + g (x + t) * 1 +
      (deriv f (x - t) * 1 - g (x - t) * 1)) / 2 =
      (deriv f (x + t) + g (x + t) + deriv f (x - t) - g (x - t)) / 2 := by ring
  rwa [heq] at htot

theorem wave_solution (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    (∀ x, wave f g 0 x = f x ∧ deriv (fun t => wave f g t x) 0 = g x) ∧
    ∀ t x, deriv (fun s => deriv (fun r => wave f g r x) s) t = deriv (deriv (wave f g t)) x := by
  have hf_cont : Continuous f := hf.continuous
  have hg_cont : Continuous g := hg.continuous
  have hdf_diff : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hf).2.2.differentiable (by norm_num)
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  constructor
  · intro x
    refine ⟨?_, ?_⟩
    · rw [wave_eq_dalembert hf_cont hg_cont 0 x]; simp
    · rw [(hasDerivAt_wave_t hf hg x 0).deriv]; simp
  · intro t x
    have hdt_fun : (fun s => deriv (fun r => wave f g r x) s) =
        (fun s => (deriv f (x + s) + g (x + s) - deriv f (x - s) + g (x - s)) / 2) := by
      ext s; exact (hasDerivAt_wave_t hf hg x s).deriv
    have hdx_fun : deriv (wave f g t) =
        (fun y => (deriv f (y + t) + g (y + t) + deriv f (y - t) - g (y - t)) / 2) := by
      ext y; exact (hasDerivAt_wave_x hf hg t y).deriv
    have hadd_t : HasDerivAt (fun s : ℝ => x + s) 1 t := (hasDerivAt_id' t).const_add x
    have hsub_t : HasDerivAt (fun s : ℝ => x - s) (-1) t := hasDerivAt_const_sub_id x t
    have ht1 : HasDerivAt (fun s => deriv f (x + s)) (deriv (deriv f) (x + t) * 1) t :=
      HasDerivAt.comp t (hdf_diff (x + t)).hasDerivAt hadd_t
    have ht2 : HasDerivAt (fun s => g (x + s)) (deriv g (x + t) * 1) t :=
      HasDerivAt.comp t (hg_diff (x + t)).hasDerivAt hadd_t
    have ht3 : HasDerivAt (fun s => deriv f (x - s)) (deriv (deriv f) (x - t) * (-1)) t :=
      HasDerivAt.comp t (hdf_diff (x - t)).hasDerivAt hsub_t
    have ht4 : HasDerivAt (fun s => g (x - s)) (deriv g (x - t) * (-1)) t :=
      HasDerivAt.comp t (hg_diff (x - t)).hasDerivAt hsub_t
    have hdt2 : HasDerivAt (fun s => deriv (fun r => wave f g r x) s)
        ((deriv (deriv f) (x + t) + deriv g (x + t) +
          deriv (deriv f) (x - t) - deriv g (x - t)) / 2) t := by
      rw [hdt_fun]
      have htot := (((ht1.add ht2).sub ht3).add ht4).div_const 2
      have heq : (deriv (deriv f) (x + t) * 1 + deriv g (x + t) * 1 -
          deriv (deriv f) (x - t) * (-1) + deriv g (x - t) * (-1)) / 2 =
          (deriv (deriv f) (x + t) + deriv g (x + t) +
            deriv (deriv f) (x - t) - deriv g (x - t)) / 2 := by ring
      rwa [heq] at htot
    have hadd_x : HasDerivAt (fun y : ℝ => y + t) 1 x := (hasDerivAt_id' x).add_const t
    have hsub_x : HasDerivAt (fun y : ℝ => y - t) 1 x := (hasDerivAt_id' x).sub_const t
    have hx1 : HasDerivAt (fun y => deriv f (y + t)) (deriv (deriv f) (x + t) * 1) x := by
      simpa only [Function.comp_def] using
        HasDerivAt.comp x (hdf_diff (x + t)).hasDerivAt hadd_x
    have hx2 : HasDerivAt (fun y => g (y + t)) (deriv g (x + t) * 1) x :=
      HasDerivAt.comp x (hg_diff (x + t)).hasDerivAt hadd_x
    have hx3 : HasDerivAt (fun y => deriv f (y - t)) (deriv (deriv f) (x - t) * 1) x := by
      simpa only [Function.comp_def] using
        HasDerivAt.comp x (hdf_diff (x - t)).hasDerivAt hsub_x
    have hx4 : HasDerivAt (fun y => g (y - t)) (deriv g (x - t) * 1) x :=
      HasDerivAt.comp x (hg_diff (x - t)).hasDerivAt hsub_x
    have hdx2 : HasDerivAt (deriv (wave f g t))
        ((deriv (deriv f) (x + t) + deriv g (x + t) +
          deriv (deriv f) (x - t) - deriv g (x - t)) / 2) x := by
      rw [hdx_fun]
      have htot := (((hx1.add hx2).add hx3).sub hx4).div_const 2
      have heq : (deriv (deriv f) (x + t) * 1 + deriv g (x + t) * 1 +
          deriv (deriv f) (x - t) * 1 - deriv g (x - t) * 1) / 2 =
          (deriv (deriv f) (x + t) + deriv g (x + t) +
            deriv (deriv f) (x - t) - deriv g (x - t)) / 2 := by ring
      rwa [heq] at htot
    rw [hdt2.deriv, hdx2.deriv]

end MO449460Proof

theorem OMA.solution : type_of% @OMA.S_mo_449460.main :=
  MO449460Proof.wave_solution
