import OMAStatements.S_mo_432272

section

noncomputable section
open MeasureTheory Set FourierTransform
open scoped Convolution
namespace OMA.S_mo_432272

def window (x : ℝ) : ℝ :=
  (Icc (-(1/2 : ℝ)) (1/2)).indicator (fun t => 2 * Real.cos (Real.pi*t)) x

def amplitude (x : ℝ) : ℝ := ∫ t : ℝ, window t * Real.cos (2*Real.pi*t*x)

def witness (x : ℝ) : ℝ := (amplitude x)^2

def kernel (x : ℝ) : ℝ := ∫ t : ℝ, window t * window (x-t)

theorem continuous_window : Continuous window := by
  apply Continuous.indicator
  · intro a ha
    rw [frontier_Icc (by norm_num)] at ha
    rcases ha with h | h
    · change a = -(1 / 2 : ℝ) at h
      subst a
      rw [show Real.pi * -(1/2 : ℝ) = -(Real.pi/2) by ring]
      simp
    · change a = 1 / 2 at h
      subst a
      rw [show Real.pi * (1/2 : ℝ) = Real.pi/2 by ring]
      simp
  · fun_prop

theorem compact_window : HasCompactSupport window :=
  HasCompactSupport.intro (K := Icc (-(1/2:ℝ)) (1/2)) isCompact_Icc
    (fun _ hx => indicator_of_notMem hx _)

theorem window_neg (x : ℝ) : window (-x) = window x := by
  have hx : -x ∈ Icc (-(1/2:ℝ)) (1/2) ↔ x ∈ Icc (-(1/2:ℝ)) (1/2) := by
    simp only [mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  simp only [window, indicator, hx, mul_neg, Real.cos_neg]

theorem amplitude_neg (x : ℝ) : amplitude (-x) = amplitude x := by
  simp only [amplitude, mul_neg, Real.cos_neg]

theorem amplitude_interval (x : ℝ) :
    amplitude x = ∫ t in (-(1/2:ℝ))..(1/2),
      2 * Real.cos (Real.pi*t) * Real.cos (2*Real.pi*t*x) := by
  unfold amplitude window
  rw [intervalIntegral.integral_of_le (show -(1/2:ℝ) ≤ 1/2 by norm_num),
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  congr 1
  funext t
  exact (Set.indicator_mul_left _ _ (fun t => Real.cos (2 * Real.pi * t * x))).symm

theorem amplitude_bound (x : ℝ) : |amplitude x| ≤ 2 := by
  rw [amplitude_interval]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(1/2:ℝ)) (b := (1/2:ℝ))
    (f := fun t => 2 * Real.cos (Real.pi*t) * Real.cos (2*Real.pi*t*x))
    (C := 2) (fun t _ => by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ (2:ℝ) by norm_num)]
      calc
        _ ≤ (2:ℝ) * 1 * 1 := by gcongr <;> exact Real.abs_cos_le_one _
        _ = 2 := by norm_num)
  norm_num [Real.norm_eq_abs] at h ⊢
  exact h

theorem amplitude_decay (x : ℝ) : |x * amplitude x| ≤ 1 := by
  let A := fun t : ℝ => Real.cos (Real.pi*t) * Real.sin (2*Real.pi*t*x) / Real.pi
  let C := fun t : ℝ => 2*Real.cos (Real.pi*t)*Real.cos (2*Real.pi*t*x)
  let S := fun t : ℝ => Real.sin (Real.pi*t)*Real.sin (2*Real.pi*t*x)
  have hd (t : ℝ) : HasDerivAt A (x*C t-S t) t := by
    dsimp only [A,C,S]
    have hc := ((hasDerivAt_id t).const_mul Real.pi).cos
    have hs := (((hasDerivAt_id t).const_mul (2*Real.pi)).mul_const x).sin
    convert (hc.mul hs).div_const Real.pi using 1
    all_goals first | rfl | (simp only [id_eq, mul_one]; field_simp; ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -(1/2:ℝ)) (b := (1/2:ℝ))
    (fun t _ => hd t) (show IntervalIntegrable (fun t => x*C t-S t) volume _ _ from
      (show Continuous _ by dsimp [C,S]; fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (by dsimp [C]; exact (by fun_prop : Continuous _).intervalIntegrable _ _)
    (by dsimp [S]; exact (by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at h
  have ha : A (1/2) = 0 ∧ A (-(1/2)) = 0 := by
    simp only [A, show Real.pi * (1/2:ℝ) = Real.pi/2 by ring,
      show Real.pi * -(1/2:ℝ) = -(Real.pi/2) by ring, Real.cos_neg, Real.cos_pi_div_two, zero_mul, zero_div, and_self]
  rw [ha.1, ha.2, sub_self, sub_eq_zero] at h
  rw [amplitude_interval, show x * (∫ t in -(1/2:ℝ)..1/2, C t) = _ from h]
  have hs := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(1/2:ℝ)) (b := (1/2:ℝ))
    (f := S) (C := 1) (fun t _ => by
      simp only [S, Real.norm_eq_abs, abs_mul]
      simpa using mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one)
  norm_num [Real.norm_eq_abs] at hs ⊢
  exact hs


theorem fourier_window (x : ℝ) :
    𝓕 (fun t => (window t : ℂ)) x = (amplitude x : ℂ) := by
  let z (t : ℝ) := Complex.exp (((-2*Real.pi*t*x : ℝ) : ℂ)*Complex.I) * (window t : ℂ)
  have hz : Integrable z := by
    apply Continuous.integrable_of_hasCompactSupport
    · dsimp only [z]
      exact (by fun_prop : Continuous (fun t : ℝ => Complex.exp (((-2*Real.pi*t*x : ℝ) : ℂ)*Complex.I))).mul
        (Complex.continuous_ofReal.comp continuous_window)
    · exact HasCompactSupport.intro (K := Icc (-(1/2:ℝ)) (1/2)) isCompact_Icc
        (fun t ht => by simp only [z, window, indicator_of_notMem ht, Complex.ofReal_zero, mul_zero])
  have hr (t : ℝ) : (z t).re = window t * Real.cos (2*Real.pi*t*x) := by
    simp only [z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re, neg_mul, Real.cos_neg]
    ring
  have hi (t : ℝ) : (z t).im = - (window t * Real.sin (2*Real.pi*t*x)) := by
    simp only [z, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.exp_ofReal_mul_I_im, neg_mul, Real.sin_neg]
    ring
  have ho : (∫ t : ℝ, (z t).im) = 0 := by
    have he := integral_neg_eq_self (fun t => (z t).im) volume
    have hodd (t : ℝ) : (z (-t)).im = -(z t).im := by
      simp only [hi, window_neg, mul_neg, neg_mul, Real.sin_neg, neg_neg]
    simp only [hodd, integral_neg] at he
    linarith
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ t, z t) = _
  apply Complex.ext
  · change RCLike.re (∫ t, z t) = amplitude x
    rw [← integral_re hz]
    change (∫ t, (z t).re) = amplitude x
    simp only [hr, amplitude]
  · change RCLike.im (∫ t, z t) = 0
    rw [← integral_im hz]
    exact ho

theorem continuous_amplitude : Continuous amplitude := by
  have hi : Integrable (fun t => (window t : ℂ)) := (continuous_window.integrable_of_hasCompactSupport (μ := volume) compact_window).ofReal
  have hft : Continuous (𝓕 (fun t => (window t : ℂ))) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hi)]
    exact BoundedContinuousFunction.continuous _
  convert Complex.continuous_re.comp hft using 1
  funext x
  simp [fourier_window]

theorem witness_integrable : Integrable witness := by
  have hb (x : ℝ) : witness x * (1 + x^2) ≤ 5 := by
    have h1 := sq_le_sq₀ (abs_nonneg (amplitude x)) (by norm_num : (0:ℝ)≤2) |>.mpr (amplitude_bound x)
    have h2 := sq_le_sq₀ (abs_nonneg (x*amplitude x)) (by norm_num : (0:ℝ)≤1) |>.mpr (amplitude_decay x)
    simp only [sq_abs] at h1 h2
    dsimp [witness]
    nlinarith
  apply (integrable_inv_one_add_sq.const_mul (5:ℝ)).mono'
    (continuous_amplitude.pow 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr (hb x)

theorem witness_memLp_two : MemLp witness 2 := by
  have hm : AEStronglyMeasurable witness volume := (continuous_amplitude.pow 2).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  simp only [sq]
  apply witness_integrable.bdd_mul hm (c := (4:ℝ))
  filter_upwards with x
  rw [Real.norm_eq_abs, witness, abs_of_nonneg (sq_nonneg _)]
  have h := sq_le_sq₀ (abs_nonneg (amplitude x)) (by norm_num : (0:ℝ)≤2) |>.mpr (amplitude_bound x)
  norm_num [sq_abs] at h
  exact h

theorem continuous_kernel : Continuous kernel :=
  compact_window.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    continuous_window.locallyIntegrable continuous_window

theorem compact_kernel : HasCompactSupport kernel :=
  compact_window.convolution (μ := volume) (ContinuousLinearMap.mul ℝ ℝ) compact_window

theorem kernel_integrable : Integrable kernel := continuous_kernel.integrable_of_hasCompactSupport compact_kernel

theorem kernel_memLp_two : MemLp kernel 2 :=
  continuous_kernel.memLp_of_hasCompactSupport compact_kernel

theorem fourier_kernel (x : ℝ) :
    𝓕 (fun t => (kernel t : ℂ)) x = (witness x : ℂ) := by
  have hrepr : (fun t => (kernel t : ℂ)) = ((fun t => (window t : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun t => (window t : ℂ))) := by
    funext t
    simp [convolution, kernel, ← Complex.ofReal_mul, integral_complex_ofReal]
  have hi : Integrable (fun t => (window t : ℂ)) := (continuous_window.integrable_of_hasCompactSupport (μ := volume) compact_window).ofReal
  rw [hrepr, Real.fourier_mul_convolution_eq hi hi, fourier_window]
  simp [witness, pow_two]

theorem fourier_witness (x : ℝ) :
    𝓕 (fun t => (witness t : ℂ)) x = (kernel x : ℂ) := by
  have h : (𝓕 (fun t => (kernel t : ℂ))) = fun t => (witness t : ℂ) := funext fourier_kernel
  have ht : Integrable (𝓕 (fun t => (kernel t : ℂ))) := h ▸ witness_integrable.ofReal
  have hinv := kernel_integrable.ofReal.fourier_fourierInv_eq ht
    (v := x) (Complex.continuous_ofReal.comp continuous_kernel).continuousAt
  have hi : 𝓕⁻ (fun t => (kernel t : ℂ)) = fun t => (witness t : ℂ) := by
    funext t
    rw [Real.fourierInv_eq_fourier_neg, fourier_kernel]
    simp only [witness, amplitude_neg]
  rwa [hi] at hinv

end OMA.S_mo_432272

end

section

namespace OMA.S_mo_432272
open MeasureTheory Set Real

noncomputable def radialSection (r : ℝ) : ℝ :=
  2 * (1-r) * Real.cos (Real.pi*r) + 2/Real.pi * Real.sin (Real.pi*r)

noncomputable def radialKernel (x : ℝ) : ℝ := radialSection (min |x| 1)

theorem radialSection_antitone : AntitoneOn radialSection (Icc 0 1) := by
  have hd (r : ℝ) : HasDerivAt radialSection
      (-(2*Real.pi*(1-r)*Real.sin (Real.pi*r))) r := by
    unfold radialSection
    have h := ((Real.hasDerivAt_cos (Real.pi*r)).comp r
      ((hasDerivAt_id r).const_mul Real.pi))
    have j := ((Real.hasDerivAt_sin (Real.pi*r)).comp r
      ((hasDerivAt_id r).const_mul Real.pi))
    refine (((((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r)).const_mul 2).mul h).add
      (j.const_mul (2/Real.pi))).congr_deriv ?_
    dsimp
    field_simp
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (fun r _ => (hd r).continuousAt.continuousWithinAt)
    (fun r _ => (hd r).differentiableAt.differentiableWithinAt)
  intro r hr
  rw [interior_Icc] at hr
  rw [(hd r).deriv]
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (x := Real.pi*r)
    (mul_nonneg Real.pi_pos.le hr.1.le)
    (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hr.2.le)])
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hr.2.le)) hsin)

@[simp] theorem radialSection_zero : radialSection 0 = 2 := by simp [radialSection]
@[simp] theorem radialSection_one : radialSection 1 = 0 := by simp [radialSection]

theorem radialKernel_variation : eVariationOn radialKernel univ = 4 := by
  have hi (x : ℝ) : min |x| 1 ∈ Icc (0:ℝ) 1 := ⟨le_min (abs_nonneg _) (by norm_num), min_le_right ..⟩
  have bounds (x : ℝ) : radialKernel x ∈ Icc (0:ℝ) 2 := by
    constructor
    · simpa [radialKernel] using
        radialSection_antitone (hi x) (show (1:ℝ) ∈ Icc 0 1 by norm_num) (hi x).2
    · simpa [radialKernel] using
        radialSection_antitone (show (0:ℝ) ∈ Icc 0 1 by norm_num) (hi x) (hi x).1
  have hm : MonotoneOn radialKernel (Iic 0) := by
    intro a ha b hb hab
    apply radialSection_antitone (hi b) (hi a)
    simpa [abs_of_nonpos (show a ≤ 0 from ha), abs_of_nonpos (show b ≤ 0 from hb)]
      using min_le_min_right (1:ℝ) (neg_le_neg hab)
  have ha : AntitoneOn radialKernel (Ici 0) := by
    intro a ha b hb hab
    apply radialSection_antitone (hi a) (hi b)
    simpa [abs_of_nonneg (show 0 ≤ a from ha), abs_of_nonneg (show 0 ≤ b from hb)]
      using min_le_min_right (1:ℝ) hab
  have vl : eVariationOn radialKernel (Iic 0) = 2 := by
    apply le_antisymm
    · simpa using eVariationOn.comp_le_of_monotoneOn (id : ℝ → ℝ) radialKernel hm
        (s := Icc 0 2) (fun x _ => bounds x)
    · have v := eVariationOn.edist_le radialKernel
          (s := Iic 0) (x := (-1:ℝ)) (y := 0) (by norm_num) (by simp)
      norm_num [radialKernel, edist_dist, Real.dist_eq] at v ⊢
      exact v
  have vr : eVariationOn radialKernel (Ici 0) = 2 := by
    apply le_antisymm
    · simpa using eVariationOn.comp_le_of_antitoneOn (id : ℝ → ℝ) radialKernel ha
        (s := Icc 0 2) (fun x _ => bounds x)
    · have v := eVariationOn.edist_le radialKernel
          (s := Ici 0) (x := (1:ℝ)) (y := 0) (by norm_num) (by simp)
      norm_num [radialKernel, edist_dist, Real.dist_eq] at v ⊢
      exact v
  have eq := eVariationOn.union radialKernel (isGreatest_Iic (a := (0:ℝ))) (isLeast_Ici (a := (0:ℝ)))
  rw [Iic_union_Ici, vl, vr] at eq
  norm_num at eq ⊢
  exact eq

theorem radialKernel_variation_bound (u : ℕ → ℝ) (hu : Monotone u) (n : ℕ) :
    ∑ j ∈ Finset.range n, ‖(radialKernel (u (j+1)) : ℂ) - radialKernel (u j)‖ ≤ 4 := by
  have h := eVariationOn.sum_le (f := radialKernel) (s := (univ : Set ℝ)) (n := n)
    hu (fun _ => mem_univ _)
  rw [radialKernel_variation] at h
  simp only [edist_dist, Real.dist_eq] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)] at h
  have h' : (∑ j ∈ Finset.range n, |radialKernel (u (j+1))-radialKernel (u j)|) ≤ 4 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 4)).mp
    simpa using h
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h'

private theorem kernel_integral (r : ℝ) (hr : 0 ≤ r) :
    kernel r = ∫ t in Icc (r-1/2) (1/2:ℝ), (2*Real.cos (Real.pi*t)) *
      (2*Real.cos (Real.pi*(r-t))) := by
  unfold kernel
  rw [← integral_indicator measurableSet_Icc]
  congr 1
  funext t
  by_cases ht : t ∈ Icc (r-1/2) (1/2:ℝ)
  · have h1 : t ∈ Icc (-(1/2:ℝ)) (1/2) := ⟨by linarith [ht.1], ht.2⟩
    have h2 : r-t ∈ Icc (-(1/2:ℝ)) (1/2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simp only [window, indicator_of_mem ht, indicator_of_mem h1, indicator_of_mem h2]
  · by_cases ht₁ : t ∈ Icc (-(1/2:ℝ)) (1/2)
    · have ht₂ : r-t ∉ Icc (-(1/2:ℝ)) (1/2) := by
        intro h
        exact ht ⟨by linarith [h.2], ht₁.2⟩
      simp only [window, indicator_of_notMem ht, indicator_of_notMem ht₂, mul_zero]
    · simp only [window, indicator_of_notMem ht, indicator_of_notMem ht₁, zero_mul]

private theorem kernel_inside (r : ℝ) (hr : r ∈ Icc 0 1) :
    kernel r = radialSection r := by
  rw [kernel_integral r hr.1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [hr.2])]
  let P : ℝ → ℝ := fun t => 2*t*Real.cos (Real.pi*r) +
    Real.sin (2*Real.pi*t-Real.pi*r)/Real.pi
  have der (t : ℝ) : HasDerivAt P
      (2*Real.cos (Real.pi*t)*(2*Real.cos (Real.pi*(r-t)))) t := by
    have d1 := (((hasDerivAt_id t).const_mul (2*Real.pi)).sub_const (Real.pi*r))
    refine ((((hasDerivAt_id t).const_mul (2:ℝ)).mul_const (Real.cos (Real.pi*r))).add
      (((Real.hasDerivAt_sin _).comp t d1).div_const Real.pi)).congr_deriv ?_
    have cs := Real.two_mul_cos_mul_cos (Real.pi*t) (Real.pi*(r-t))
    rw [show Real.pi*t - Real.pi*(r-t) = 2*Real.pi*t-Real.pi*r by ring,
      show Real.pi*t + Real.pi*(r-t) = Real.pi*r by ring] at cs
    dsimp
    field_simp
    rw [show 2*π*t-π*r = π*(2*t-r) by ring] at cs
    nlinarith [cs]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [P, radialSection]
  rw [show 2*Real.pi*(1/2)-Real.pi*r = Real.pi-Real.pi*r by ring,
    show 2*Real.pi*(r-1/2)-Real.pi*r = Real.pi*r-Real.pi by ring,
    Real.sin_pi_sub, Real.sin_sub_pi]
  ring

theorem kernel_radial (r : ℝ) : kernel r = radialKernel r := by
  have pos (x : ℝ) (hx : 0 ≤ x) : kernel x = radialKernel x := by
    by_cases h : x ≤ 1
    · simpa [radialKernel, abs_of_nonneg hx, min_eq_left h] using kernel_inside x ⟨hx,h⟩
    · rw [kernel_integral x hx, Icc_eq_empty_of_lt (by linarith : (1/2:ℝ)<x-1/2)]
      simp [radialKernel, radialSection, abs_of_nonneg hx, min_eq_right (le_of_not_ge h)]
  rcases le_or_gt 0 r with hr|hr
  · exact pos _ hr
  · have e : kernel r = kernel (-r) := by
      unfold kernel
      rw [← integral_neg_eq_self (fun t : ℝ => window t * window (r-t))]
      congr 1
      funext t
      rw [window_neg, show r - -t = -(-r-t) by ring, window_neg]
    simpa [e, radialKernel] using pos (-r) (by linarith)

private theorem amp_interval (x : ℝ) : amplitude x =
    ∫ t in Icc (-(1/2:ℝ)) (1/2), 2*Real.cos (Real.pi*t)*Real.cos (2*Real.pi*t*x) := by
  unfold amplitude
  rw [← integral_indicator measurableSet_Icc]
  congr 1
  funext t
  by_cases h : t ∈ Icc (-(1/2:ℝ)) (1/2)
  · simp only [window, indicator_of_mem h]
  · simp only [window, indicator_of_notMem h, zero_mul]

theorem amplitude_ge_one {x : ℝ} (hx : |x| ≤ 1/2) : 1 ≤ amplitude x := by
  have hmass := kernel_integral 0 (le_refl _)
  rw [kernel_radial] at hmass
  norm_num [radialKernel, radialSection] at hmass
  rw [amp_interval]
  have hh : ∫ t in Icc (-(1/2:ℝ)) (1/2), 2*Real.cos (Real.pi*t)*(Real.cos (Real.pi*t)) = 1 := by
    have h : (∫ t in Icc (-(1/2:ℝ)) (1/2), 2*(2*Real.cos (Real.pi*t)*Real.cos (Real.pi*t))) =
         2*(∫ t in Icc (-(1/2:ℝ)) (1/2), 2*Real.cos (Real.pi*t)*Real.cos (Real.pi*t)) :=
      integral_const_mul _ _
    simp_rw [show ∀ a : ℝ, 2*a*(2*a) = 2*(2*a*a) by intro a; ring] at hmass
    rw [h] at hmass
    linarith
  nth_rw 1 [← hh]
  apply setIntegral_mono_on
    ((by fun_prop : Continuous (fun t : ℝ => 2*Real.cos (Real.pi*t)*Real.cos (Real.pi*t))).continuousOn.integrableOn_compact isCompact_Icc)
    ((by fun_prop : Continuous (fun t : ℝ => 2*Real.cos (Real.pi*t)*Real.cos (2*Real.pi*t*x))).continuousOn.integrableOn_compact isCompact_Icc)
    measurableSet_Icc
  intro t ht
  have ht' : |t| ≤ 1/2 := abs_le.mpr ht
  have cospos : 0 ≤ Real.cos (Real.pi*t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht.1)],
      by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht.2)]⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.cos_abs (Real.pi*t), ← Real.cos_abs (2*Real.pi*t*x)]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
  · rw [abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left (show |t| ≤ 1 by linarith) Real.pi_pos.le).trans_eq (mul_one _)
  · simp only [abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg t)) (sub_nonneg.mpr hx)]

theorem kernel_variation_bound (u : ℕ → ℝ) (hu : Monotone u) (n : ℕ) :
    ∑ j ∈ Finset.range n, ‖(kernel (u (j+1)) : ℂ) - kernel (u j)‖ ≤ 4 := by
  simpa only [kernel_radial] using radialKernel_variation_bound u hu n

end OMA.S_mo_432272

end

section

open Set MeasureTheory Finset Filter
open scoped BigOperators ComplexConjugate Topology
namespace OMA.S_mo_432272
noncomputable section

def character (t : ℝ) : ℂ := Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (t:ℂ))
def fejer (n:ℕ) (u:ℝ) : ℝ := ‖∑ j ∈ Finset.range n, character ((j:ℝ)*u)‖^2 / n

private lemma char_cont : Continuous character := by unfold character; fun_prop
private lemma char_norm (u : ℝ) : ‖character u‖ = 1 := by simp [character, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
private lemma char_add (x y : ℝ) : character (x+y) = character x * character y := by
  simp [character, mul_add, Complex.exp_add]
private lemma char_nat (n : ℕ) : character n = 1 := by
  unfold character
  simpa only [Complex.ofReal_natCast, mul_comm (2*(Real.pi:ℂ)*Complex.I)] using Complex.exp_nat_mul_two_pi_mul_I n
private lemma char_nmul (k : ℕ) (u : ℝ) : character ((k:ℝ)*u) = (character u)^k := by
  induction k with
  | zero => simp [character]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, char_add, ih, pow_succ]
private lemma char_neq_one (u : ℝ) (hu : ∀ k : ℤ, u ≠ k) : character u ≠ 1 := by
  intro e
  rcases Complex.exp_eq_one_iff.mp e with ⟨k,h⟩
  have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  apply hu k
  have eq : (u:ℂ) = (k:ℂ) := mul_left_cancel₀ hpi (by simpa [mul_comm (k:ℂ)] using h)
  exact_mod_cast eq

private lemma fejer_cont (n : ℕ) : Continuous (fejer n) := by
  unfold fejer
  (unfold character; fun_prop)
private lemma fejer_nn (n : ℕ) (x:ℝ) : 0 ≤ fejer n x := by unfold fejer; positivity
private lemma fejer_le_n (n : ℕ) (u : ℝ) : fejer n u ≤ n := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [fejer]
  have hh := norm_sum_le (range n) (fun j : ℕ => character ((j:ℝ)*u))
  simp [char_norm] at hh
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).2
  exact (sq_le_sq' (by linarith [norm_nonneg (∑ j ∈ range n, character ((j:ℝ)*u))]) hh).trans_eq (sq _)
private lemma fejer_tail (n : ℕ) (u : ℝ) (h : character u ≠ 1) :
    fejer n u ≤ (2 / ‖character u - 1‖) ^ 2 / n := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  have he := geom_sum_mul (character u) n
  have hh := congrArg norm he
  rw [norm_mul] at hh
  have hnorm : ‖(character u)^n - 1‖ ≤ 2 := by
    exact (norm_sub_le ..).trans_eq (by norm_num [char_norm])
  simp_rw [char_nmul]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))).2 (hh.le.trans hnorm)
private lemma char_conj (u : ℝ) : conj (character u) = character (-u) := by
  simp [character, ← Complex.exp_conj, map_ofNat]
private lemma char_integral (i j : ℕ) :
    (∫ x in (0:ℝ)..1, character (((i:ℝ) - j)*x)) = if i = j then 1 else 0 := by
  split_ifs with hij
  · simp [hij, character]
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ((i:ℂ)-j)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
      (sub_ne_zero.mpr (by exact_mod_cast hij))
  have expc : Complex.exp c = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I ((i:ℤ)-j) using 2
    push_cast; dsimp [c]; ring
  change (∫ x in (0:ℝ)..1, Complex.exp (2*(Real.pi:ℂ)*Complex.I * (↑(((i:ℝ)-j)*x):ℂ))) = 0
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast, ← mul_assoc]
  change (∫ x in (0:ℝ)..1, Complex.exp (c * x)) = 0
  simp [integral_exp_mul_complex hc, expc]

private lemma fejer_mass {n : ℕ} (hn : 0 < n) :
    (∫ x in (0:ℝ)..1, fejer n x) = 1 := by
  have f (x : ℝ) : ((‖∑ j ∈ range n, character ((j:ℝ)*x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ range n, ∑ j ∈ range n, character (((i:ℝ)-j)*x) := by
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [char_conj, ← char_add]; congr 1; ring
  unfold fejer
  rw [intervalIntegral.integral_div]
  apply (div_eq_iff (Nat.cast_ne_zero.mpr hn.ne')).2
  rw [one_mul]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [f]
  rw [intervalIntegral.integral_finsetSum (fun i _ => by apply Continuous.intervalIntegrable; (unfold character; fun_prop))]
  have each (i : ℕ) : (∫ (x:ℝ) in 0..1, ∑ j ∈ range n, character (((i:ℝ)-j)*x)) =
      ∑ j ∈ range n, (if i = j then (1:ℂ) else 0) := by
    rw [intervalIntegral.integral_finsetSum (fun j _ => by apply Continuous.intervalIntegrable; (unfold character; fun_prop))]
    simp_rw [char_integral]
  simp [each, Finset.filter_true_of_mem (fun i (hi : i ∈ range n) => Finset.mem_range.mp hi)]

private lemma fejer_period (n:ℕ) : Function.Periodic (fejer n) 1 := by
  intro u
  unfold fejer
  simp [mul_add, char_add, char_nat]

private lemma fejer_periods (a : ℝ) (ha : 0<a) (n : ℕ) (hn : 0<n) :
    (∫ x in -a..a, fejer n (x/a+1/2)) = 2*a := by
  rw [intervalIntegral.integral_comp_div_add (fejer n) ha.ne' (1/2)]
  simp only [neg_div, div_self ha.ne', smul_eq_mul]
  have two := ((fejer_period n).nsmul 2).intervalIntegral_add_eq (-(1:ℝ)+1/2) 0
  have one := (fejer_period n).intervalIntegral_add_zsmul_eq (2:ℤ) 0
    (fun _ _ => (fejer_cont n).intervalIntegrable _ _)
  norm_num [fejer_mass hn] at one
  norm_num at two
  rw [show (-(1:ℝ)+1/2) = -(1/2) by norm_num,show (1:ℝ)+1/2=3/2 by norm_num]
  rw [two,one];ring

theorem fejer_concentration (a B : ℝ) (ha : 1/2 < a) (ha' : a < 1)
    (Φ : ℝ → ℝ) (hΦ : Integrable Φ) (hpos : ∀ x, 0 ≤ Φ x)
    (hdom : ∀ x ∈ Set.Icc (-(1/2):ℝ) (1/2), 1 ≤ Φ x)
    (hb : ∀ n : ℕ, (∫ x : ℝ, Φ x * fejer (2*(n+1)) (x/a + 1/2)) ≤ B) : 2*a ≤ B := by
  have ha₀ : 0<a := by linarith
  let K := (Set.Icc (-a) (-(1/2):ℝ)) ∪ (Set.Icc (1/2:ℝ) a)
  have hcpt : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hne (x : ℝ) (hx : x ∈ K) : character (x/a+1/2) ≠ 1 := by
    apply char_neq_one
    intro k hk
    rcases hx with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · have h1 : -1 < (k:ℝ) := by rw [← hk]; have : -1 ≤ x/a := (le_div_iff₀ ha₀).2 (by linarith); linarith
      have h2 : (k:ℝ) < 0 := by rw [← hk]; have : x/a < -(1/2) := (div_lt_iff₀ ha₀).2 (by linarith); linarith
      have h3 : (-1:ℤ) < k := by exact_mod_cast h1
      have h4 : k < (0:ℤ) := by exact_mod_cast h2
      omega
    · have h1 : 1 < (k:ℝ) := by rw [← hk]; have : 1/2 < x/a := (lt_div_iff₀ ha₀).2 (by linarith); linarith
      have h2 : (k:ℝ) < 2 := by rw [← hk]; have : x/a ≤ 1 := (div_le_iff₀ ha₀).2 (by linarith); linarith
      have h3 : (1:ℤ) < k := by exact_mod_cast h1
      have h4 : k < (2:ℤ) := by exact_mod_cast h2
      omega
  have hcc : ContinuousOn (fun x : ℝ => (2 / ‖character (x/a+1/2)-1‖)^2) K := by
    apply ContinuousOn.pow
    apply continuousOn_const.div (by (unfold character; fun_prop))
    intro x hx
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne x hx))
  obtain ⟨C,hC⟩ := hcpt.bddAbove_image hcc
  have step (n:ℕ) (hn : 0<n) (hB : (∫ x : ℝ, Φ x * fejer n (x/a+1/2)) ≤ B) :
      2*a ≤ B + 2*(a-1/2)*C/n := by
    let F := fun (x:ℝ) => fejer n (x/a+1/2)
    have hf : Continuous F := (fejer_cont n).comp (by fun_prop)
    have hc : Integrable (fun x => Φ x * F x) := hΦ.mul_bdd hf.aestronglyMeasurable
      (c := n) (ae_of_all _ fun x => by simpa [Real.norm_of_nonneg (fejer_nn n _),F] using fejer_le_n n (x/a+1/2))
    have tail (x:ℝ) (hx : x ∈ K) : F x ≤ C/n :=
      (fejer_tail n _ (hne x hx)).trans (div_le_div_of_nonneg_right (hC (Set.mem_image_of_mem _ hx)) (by positivity))
    have limL := intervalIntegral.integral_mono_on (μ := volume) (show -a ≤ -(1/2) by linarith)
      (hf.intervalIntegrable ..) (intervalIntegrable_const) (fun x hx => tail x (Or.inl hx))
    have limR := intervalIntegral.integral_mono_on (μ := volume) (show 1/2 ≤ a by linarith)
      (hf.intervalIntegrable ..) (intervalIntegrable_const) (fun x hx => tail x (Or.inr hx))
    have limM := intervalIntegral.integral_mono_on (μ := volume) (show -(1/2:ℝ) ≤ 1/2 by norm_num)
      (hf.intervalIntegrable ..) (hc.intervalIntegrable ..)
      (fun x hx => by exact le_mul_of_one_le_left (fejer_nn n _) (hdom x hx))
    have full : (∫ x in -(1/2:ℝ)..1/2, Φ x * F x) ≤ B :=
      (by rw [intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ)≤1/2)];
          exact (setIntegral_le_integral hc (ae_of_all _ fun x => mul_nonneg (hpos x) (fejer_nn n _))).trans hB)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable (-a) (-(1/2))) (hf.intervalIntegrable _ (1/2))
    have hsplit' := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable (-a) (1/2)) (hf.intervalIntegrable _ a)
    have hm : (∫ x in -a..a,F x) = 2*a := fejer_periods a ha₀ n hn
    simp only [intervalIntegral.integral_const, smul_eq_mul] at limL limR
    linarith only [limL,limR,limM,full,hsplit,hsplit',hm, show 2*(a-1/2)*C/(n:ℝ) = (-(1/2)- -a)*(C/n)+(a-1/2)*(C/n) by ring]
  by_contra! hlt
  obtain ⟨N,hN⟩ := exists_nat_gt (|2*(a-1/2)*C|/(2*a-B))
  have hn : 0 < 2*a-B := by linarith
  have hlarge := (div_lt_iff₀ hn).mp hN
  have hh := step (2*(N+1)) (by omega) (hb N)
  have hd : (0:ℝ) < (2*(N+1):ℕ) := by positivity
  have divlt : 2*(a-1/2)*C/((2*(N+1):ℕ):ℝ) < 2*a-B := by
    apply (div_lt_iff₀ hd).2
    push_cast
    nlinarith [le_abs_self (2*(a-1/2)*C), mul_nonneg (Nat.cast_nonneg N : 0 ≤ (N:ℝ)) hn.le]
  linarith

end
end OMA.S_mo_432272

end

section

open Set MeasureTheory Finset FourierTransform
open scoped BigOperators ComplexConjugate
namespace OMA.S_mo_432272
noncomputable section

private def phase (r x : ℝ) : ℂ := character (-(x*r))

private lemma phase_norm (r x : ℝ) : ‖phase r x‖ = 1 := by
  simp [phase, character, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma phase_int (f : ℝ → ℝ) (r : ℝ) :
    ∫ x, phase r x * (f x : ℂ) = spectrum f r := by
  rw [spectrum, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext x
  simp only [phase, character, smul_eq_mul]
  congr 2
  push_cast
  ring

private lemma sa_add (u v : ℝ) : character (u+v) = character u * character v := by
  simp [character, mul_add, Complex.exp_add]

private lemma sa_half (k : ℕ) : character ((k:ℝ)/2) = (-1:ℂ)^k := by
  induction k with
  | zero => simp [character]
  | succ k ih =>
    rw [Nat.cast_succ, add_div, sa_add, ih, pow_succ]
    congr 1
    unfold character
    convert Complex.exp_pi_mul_I using 2
    push_cast
    ring

private lemma sa_conj (u : ℝ) : conj (character u) = character (-u) := by
  unfold character
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

private lemma sa_product (j k : ℕ) (x a : ℝ) :
    character ((k:ℝ)*(x/a+1/2)) * conj (character ((j:ℝ)*(x/a+1/2))) =
      ((-1:ℂ)^k * (-1:ℂ)^j) * phase (((j:ℝ)-k)/a) x := by
  rw [show (k:ℝ)*(x/a+1/2) = (k:ℝ)*x/a + (k:ℝ)/2 by ring,
    show (j:ℝ)*(x/a+1/2) = (j:ℝ)*x/a + (j:ℝ)/2 by ring,
    sa_add, sa_add, map_mul, sa_half, sa_half, map_pow]
  simp only [map_neg, map_one, sa_conj]
  unfold phase
  rw [← show (k:ℝ)*x/a + -((j:ℝ)*x/a) = -(x*(((j:ℝ)-k)/a)) by ring, sa_add]
  ring

private def term (f : ℝ → ℝ) (a : ℝ) (k j : ℕ) (x : ℝ) : ℂ :=
  (((-1:ℂ)^k * (-1:ℂ)^j) * phase (((j:ℝ)-k)/a) x) * (f x : ℂ)

private lemma term_int {f : ℝ → ℝ} (hf : Integrable f) (a : ℝ) (k j : ℕ) :
    Integrable (term f a k j) := by
  apply Integrable.mono' hf.norm (by
    unfold term phase character
    exact ((by fun_prop : Continuous (fun x : ℝ =>
      ((-1:ℂ)^k * (-1:ℂ)^j) * Complex.exp (2 * (Real.pi:ℂ) * Complex.I *
        ((-(x*(((j:ℝ)-k)/a)):ℝ):ℂ))))).aestronglyMeasurable.mul hf.ofReal.aestronglyMeasurable)
  filter_upwards [ ] with x
  simp [term, phase_norm]

private lemma sample_expansion {f : ℝ → ℝ} (hf : Integrable f) (a : ℝ) (n : ℕ) :
    ((∫ x, f x * fejer n (x/a+1/2) : ℝ):ℂ) * n =
      ∑ k ∈ range n, ∑ j ∈ range n, ((-1:ℂ)^k * (-1:ℂ)^j) *
        spectrum f (((j:ℝ)-k)/a) := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← integral_complex_ofReal (μ := volume) (f := fun x : ℝ => f x * fejer n (x/a+1/2)), ← integral_mul_const]
  calc
    _ = ∫ x : ℝ, ∑ k ∈ range n, ∑ j ∈ range n, term f a k j x := by
      congr 1
      funext x
      simp only [fejer, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_natCast]
      rw [show (‖∑ j ∈ range n, character ((j:ℝ)*(x/a+1/2))‖:ℂ)^2 = _ from
        (Complex.mul_conj' _).symm, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, sa_product]
      unfold term
      simp only [← Finset.sum_mul]
      field_simp
    _ = _ := by
      rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun j _ => term_int hf a k j))]
      apply Finset.sum_congr rfl
      intro k hk
      rw [integral_finsetSum _ (fun j _ => term_int hf a k j)]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [term, mul_assoc, integral_const_mul, phase_int]

private lemma pair_sum (m : ℕ) (F : ℕ → ℂ) :
    ∑ k ∈ range (2*m), F k = ∑ l ∈ range m, (F (2*l)+F (2*l+1)) := by
  induction m with
  | zero => simp
  | succ m ih => simp only [Nat.mul_succ, Finset.sum_range_succ]; rw [ih]; ring

private lemma paired_column {g : ℝ → ℂ} {B a : ℝ} (hB : VariationAtMost g B)
    (ha : 0 < a) (n l : ℕ) :
    ‖(∑ j ∈ range n, ((-1:ℂ)^(2*l) * (-1:ℂ)^j) * g (((j:ℝ)-(2*l:ℕ))/a)) +
      (∑ j ∈ range n, ((-1:ℂ)^(2*l+1) * (-1:ℂ)^j) * g (((j:ℝ)-(2*l+1:ℕ))/a))‖ ≤ B := by
  let u (j : ℕ) : ℝ := ((j:ℝ)-(2*l+1:ℕ))/a
  have hmono : Monotone u := by
    intro i j hij
    dsimp only [u]
    gcongr
  have hu (j : ℕ) : u (j+1) = ((j:ℝ)-(2*l:ℕ))/a := by
    dsimp [u]; push_cast; ring
  have e : (-1:ℂ)^(2*l) = 1 := by rw [pow_mul]; norm_num
  simp only [e, pow_succ, one_mul, neg_mul]
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ j ∈ range n, ‖(-1:ℂ)^j * g (((j:ℝ)-(2*l:ℕ))/a) +
      -((-1:ℂ)^j * g (((j:ℝ)-(2*l+1:ℕ))/a))‖ := norm_sum_le .. 
    _ = ∑ j ∈ range n, ‖g (u (j+1)) - g (u j)‖ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← sub_eq_add_neg, ← mul_sub, norm_mul, hu]
      simp [u]
    _ ≤ B := hB u hmono n

theorem integrated_fejer_le {f : ℝ → ℝ} (hf : Integrable f) {a B : ℝ} (ha : 0 < a)
    (hB : VariationAtMost (spectrum f) B) (m : ℕ) :
    ∫ x, f x * fejer (2*(m+1)) (x/a+1/2) ≤ B/2 := by
  let n := 2*(m+1)
  have h := sample_expansion hf a n
  have hh := congrArg norm h
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, pair_sum] at hh
  have hu := (norm_sum_le _ _).trans <|
    Finset.sum_le_sum (fun l (_ : l ∈ Finset.range (m+1)) => paired_column hB ha n l)
  rw [← hh] at hu
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hu
  dsimp [n] at hu
  push_cast at hu
  have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
  have h2 := (mul_le_mul_iff_right₀ hm).mp (show ((m:ℝ)+1) *
      (2*|∫ x, f x * fejer (2*(m+1)) (x/a+1/2)|) ≤ ((m:ℝ)+1)*B by linarith only [hu])
  linarith [le_abs_self (∫ x, f x * fejer (2*(m+1)) (x/a+1/2))]

end
end OMA.S_mo_432272

end

section

namespace OMA.S_mo_432272
open MeasureTheory Set FourierTransform
noncomputable section

private theorem variation_lower {f : ℝ → ℝ} {B : ℝ}
    (hf : Admissible f) (hv : VariationAtMost (spectrum f) B) : 4 ≤ B := by
  obtain ⟨_,hpos,hbound,hi,_⟩ := hf
  have h (a : ℝ) (ha : 1/2 < a) (ha' : a < 1) : 2*a ≤ B/2 :=
    fejer_concentration a (B/2) ha ha' f hi hpos hbound
      (fun m => integrated_fejer_le hi (by linarith) hv m)
  by_contra! hsmall
  let a : ℝ := (max (1/2) (B/4) + 1) / 2
  have hlt : max (1/2:ℝ) (B/4) < 1 := max_lt (by norm_num) (by linarith)
  have hl := le_max_left (1/2:ℝ) (B/4)
  have hr := le_max_right (1/2:ℝ) (B/4)
  have h' := h a (by dsimp [a]; linarith) (by dsimp [a]; linarith)
  dsimp [a] at h'
  linarith

theorem witness_admissible : Admissible witness := by
  have hs : spectrum witness = fun x => (kernel x : ℂ) := funext fourier_witness
  refine ⟨fun x => by simp only [witness, amplitude_neg], fun x => sq_nonneg _, ?_,
    witness_integrable, witness_memLp_two, hs ▸ kernel_integrable.ofReal, ?_⟩
  · intro x hx
    have h := amplitude_ge_one (abs_le.mpr hx)
    unfold witness
    nlinarith [sq_nonneg (amplitude x-1)]
  · rw [hs]
    exact (Complex.continuous_ofReal.comp continuous_kernel).memLp_of_hasCompactSupport
      (compact_kernel.comp_left (show ((0:ℝ):ℂ) = 0 by simp))

theorem witness_variation : VariationAtMost (spectrum witness) 4 := by
  intro u hu n
  simpa only [spectrum, fourier_witness] using kernel_variation_bound u hu n

end
end OMA.S_mo_432272

end

namespace OMA.S_mo_432272
open MeasureTheory Set FourierTransform
noncomputable section
def modulated (a x : ℝ) : ℝ := witness x * (1 - a * Real.cos (Real.pi*x)^2)
def modulatedKernel (a x : ℝ) : ℝ :=
  (1-a/2)*kernel x - a/4 * (kernel (x-1) + kernel (x+1))

private theorem mod_factor {a : ℝ} (ha : 0≤a) (ha' : a≤1) (x : ℝ) :
    0 ≤ 1-a*Real.cos (Real.pi*x)^2 ∧ 1-a*Real.cos (Real.pi*x)^2 ≤ 1 := by
  have hh : Real.cos (Real.pi*x)^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (Real.pi*x),sq_nonneg (Real.sin (Real.pi*x))]
  constructor
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hh)]
  · nlinarith [mul_nonneg ha (sq_nonneg (Real.cos (Real.pi*x)))]

theorem modulated_nonneg {a : ℝ} (ha : 0≤a) (ha' : a≤1) (x : ℝ) : 0 ≤ modulated a x :=
  mul_nonneg (sq_nonneg _) (mod_factor ha ha' x).1
theorem modulated_neg (a x : ℝ) : modulated a (-x) = modulated a x := by
  simp [modulated,witness,amplitude_neg]
theorem continuous_modulated (a : ℝ) : Continuous (modulated a) :=
  (continuous_amplitude.pow 2).mul (by fun_prop)
theorem modulated_integrable {a : ℝ} (ha : 0≤a) (ha' : a≤1) : Integrable (modulated a) := by
  apply witness_integrable.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
  exact ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (mod_factor ha ha' x).1]; exact (mod_factor ha ha' x).2
theorem modulated_memLp_two {a : ℝ} (ha : 0≤a) (ha' : a≤1) : MemLp (modulated a) 2 := by
  apply witness_memLp_two.mono (continuous_modulated a).aestronglyMeasurable
  filter_upwards with x
  simp only [Real.norm_eq_abs,abs_of_nonneg (modulated_nonneg ha ha' x),abs_of_nonneg (show 0≤witness x from sq_nonneg (amplitude x))]
  exact (mul_le_mul_of_nonneg_left (mod_factor ha ha' x).2 (sq_nonneg (amplitude x))).trans_eq (mul_one _)

private def modChar (x s : ℝ) := Complex.exp (((-2*Real.pi*x*s : ℝ) : ℂ)*Complex.I)
private theorem modChar_add (x s t : ℝ) : modChar x (s+t) = modChar x s * modChar x t := by
  simp [modChar, mul_add, add_mul, Complex.exp_add]
private theorem modChar_cos (x : ℝ) :
    modChar x (-1) + modChar x 1 = 4*(Real.cos (Real.pi*x):ℂ)^2-2 := by
  have hc := congrArg (fun t : ℝ => (t:ℂ)) (Real.cos_two_mul (Real.pi*x))
  push_cast at hc
  rw [Complex.cos] at hc
  dsimp only [modChar]
  push_cast
  convert (show _ from congrArg (fun z : ℂ => 2*z) hc) using 1 <;> ring_nf

theorem fourier_modulated (a s : ℝ) :
    𝓕 (fun t => (modulated a t : ℂ)) s = (modulatedKernel a s : ℂ) := by
  let F (s x : ℝ) := modChar x s * (witness x:ℂ)
  have hf (s : ℝ) : Integrable (F s) := by
    apply witness_integrable.ofReal.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by dsimp [modChar];fun_prop))
    filter_upwards with x
    simp [modChar,Complex.norm_exp,Complex.mul_re]
  have hft (s : ℝ) : (∫ x : ℝ, F s x) = (kernel s:ℂ) := by
    simpa only [F,modChar,Real.fourier_real_eq_integral_exp_smul,smul_eq_mul] using fourier_witness s
  have e (x : ℝ) : modChar x s * (modulated a x:ℂ) =
      (1-(a:ℂ)/2)* F s x - ((a:ℂ)/4)*(F (s-1) x + F (s+1) x) := by
    rw [sub_eq_add_neg s 1]
    dsimp only [F,modulated]; push_cast
    rw [modChar_add,modChar_add]
    have ec := modChar_cos x
    push_cast at ec
    linear_combination (norm := ring) ((a:ℂ)/4 * modChar x s * (witness x:ℂ)) * ec
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x, modChar x s * (modulated a x:ℂ)) = _
  simp_rw [e]
  rw [integral_sub (f := fun x => (1-(a:ℂ)/2)*F s x) (g := fun x => ((a:ℂ)/4)*(F (s-1) x+F (s+1) x)) ((hf s).const_mul _) (((hf (s-1)).add (hf (s+1))).const_mul _), integral_const_mul,integral_const_mul,integral_add (hf _) (hf _)]
  simp only [hft,modulatedKernel];push_cast;ring

private theorem continuous_modulatedKernel (a : ℝ) : Continuous (modulatedKernel a) := by
  exact (continuous_const.mul continuous_kernel).sub (continuous_const.mul
    ((continuous_kernel.comp (by fun_prop)).add (continuous_kernel.comp (by fun_prop))))
private theorem compact_modulatedKernel (a : ℝ) : HasCompactSupport (modulatedKernel a) := by
  have hl : HasCompactSupport (fun x : ℝ => kernel (x-1)) := compact_kernel.comp_homeomorph (Homeomorph.addRight (-1:ℝ))
  have hr : HasCompactSupport (fun x : ℝ => kernel (x+1)) := compact_kernel.comp_homeomorph (Homeomorph.addRight (1:ℝ))
  exact (compact_kernel.mul_left (f := fun _ => 1-a/2)).sub ((hl.add hr).mul_left (f := fun _ => a/4))
theorem modulatedKernel_integrable (a : ℝ) : Integrable (modulatedKernel a) :=
  (continuous_modulatedKernel a).integrable_of_hasCompactSupport (compact_modulatedKernel a)
theorem modulatedKernel_memLp_two (a : ℝ) : MemLp (modulatedKernel a) 2 :=
  (continuous_modulatedKernel a).memLp_of_hasCompactSupport (compact_modulatedKernel a)

theorem modulated_variation_bound {a : ℝ} (ha : 0≤a) (ha' : a≤1) (u : ℕ→ℝ) (hu : Monotone u) (n : ℕ) :
    ∑ j ∈ Finset.range n, ‖(modulatedKernel a (u (j+1)) : ℂ) - (modulatedKernel a (u j) : ℂ)‖ ≤ 4 := by
  let d (c : ℝ) (j : ℕ) : ℂ := (kernel (u (j+1)+c):ℂ)-kernel (u j+c)
  have h (c : ℝ) : ∑ j ∈ Finset.range n, ‖d c j‖ ≤ 4 :=
    kernel_variation_bound (fun j => u j+c) (hu.add_const c) n
  have hj (j : ℕ) : ‖(modulatedKernel a (u (j+1)):ℂ)-(modulatedKernel a (u j):ℂ)‖ ≤
        (1-a/2)*‖d 0 j‖+(a/4)*‖d (-1) j‖+(a/4)*‖d 1 j‖ := by
    have he : (modulatedKernel a (u (j+1)):ℂ)-(modulatedKernel a (u j):ℂ) =
       ((1-a/2:ℝ):ℂ) * d 0 j - ((a/4:ℝ):ℂ)*d (-1) j - ((a/4:ℝ):ℂ)*d 1 j := by
      simp only [modulatedKernel,d, add_zero, sub_eq_add_neg];push_cast;ring
    rw [he]
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ (‖((1-a/2:ℝ):ℂ)*d 0 j‖ + ‖((a/4:ℝ):ℂ)*d (-1) j‖) + ‖((a/4:ℝ):ℂ)*d 1 j‖ := by gcongr;exact norm_sub_le _ _
      _ = _ := by simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤1-a/2 by linarith),abs_of_nonneg (show 0≤a/4 by linarith)]
  refine (Finset.sum_le_sum (fun i _ => hj i)).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 := mul_le_mul_of_nonneg_left (h 0) (show 0≤1-a/2 by linarith)
  have hm := mul_le_mul_of_nonneg_left (h (-1)) (show 0≤a/4 by linarith)
  have hp := mul_le_mul_of_nonneg_left (h 1) (show 0≤a/4 by linarith)
  linarith
open MeasureTheory Real Set

private theorem sine_chord_ratio {k t : ℝ} (hk : k ∈ Icc 0 1) (ht : t ∈ Icc 0 (π/2)) :
    sin (k*t) ≤ sin (k*(π/2))*sin t := by
  let W (x : ℝ) := k * cos (k*x)*sin x - sin (k*x)*cos x
  have dw (x : ℝ) : HasDerivAt W ((1-k^2)*sin (k*x)*sin x) x := by
    have d := (hasDerivAt_id x).const_mul k
    refine (((((Real.hasDerivAt_cos (k*x)).comp x d).const_mul k).mul
      (Real.hasDerivAt_sin x)).sub (((Real.hasDerivAt_sin _).comp x d).mul
      (Real.hasDerivAt_cos x))).congr_deriv ?_
    dsimp; ring
  have Wmono : MonotoneOn W (Icc 0 (π/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun x _ => (dw x).continuousAt.continuousWithinAt)
      (fun x _ => (dw x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(dw x).deriv]
    have sp := Real.pi_pos
    have s1 := Real.sin_nonneg_of_nonneg_of_le_pi (x := x) hx.1.le (by linarith [hx.2])
    have s2 := Real.sin_nonneg_of_nonneg_of_le_pi (x := k*x) (mul_nonneg hk.1 hx.1.le)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hk.2) hx.1.le,hx.2])
    exact mul_nonneg (mul_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hk.2) (add_nonneg hk.1 zero_le_one)]) s2) s1
  have wpos {x : ℝ} (hx : x ∈ Icc 0 (π/2)) : 0 ≤ W x := by
    have h := Wmono (show (0:ℝ) ∈ Icc 0 (π/2) from ⟨le_rfl,by positivity⟩) hx hx.1
    simpa [W] using h
  rcases ht.1.eq_or_lt with e | tp
  · simp [← e]
  have sp {x : ℝ} (hx : x ∈ Icc t (π/2)) : 0 < sin x :=
    Real.sin_pos_of_pos_of_lt_pi (tp.trans_le hx.1) (by linarith [hx.2,Real.pi_pos])
  have dd {x : ℝ} (hx : x ∈ Icc t (π/2)) :
      HasDerivAt (fun z : ℝ => sin (k*z)/sin z) (W x / (sin x)^2) x := by
    refine (((Real.hasDerivAt_sin _).comp x ((hasDerivAt_id x).const_mul k)).div
      (Real.hasDerivAt_sin x) (sp hx).ne').congr_deriv ?_
    dsimp [W]; ring
  have mono : MonotoneOn (fun z : ℝ => sin (k*z)/sin z) (Icc t (π/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun x hx => (dd hx).continuousAt.continuousWithinAt)
      (fun x hx => (dd (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have H : x ∈ Icc t (π/2) := interior_subset hx
    rw [(dd H).deriv]
    exact div_nonneg (wpos ⟨ht.1.trans H.1,H.2⟩) (sq_nonneg _)
  have M := mono (show t ∈ Icc t (π/2) from ⟨le_rfl,ht.2⟩)
    (show π/2 ∈ Icc t (π/2) from ⟨ht.2,le_rfl⟩) ht.2
  simpa using (div_le_iff₀ (sp ⟨le_rfl,ht.2⟩)).mp M

theorem cosine_chord {s x : ℝ} (hs : s ∈ Icc 0 1) (hx : x ∈ Icc 0 (π/2)) :
    cos (s*(π/2)) + (1-cos (s*(π/2))) * (cos x)^2 ≤ cos (s*x) := by
  have hk : s/2 ∈ Icc 0 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have a := sine_chord_ratio hk hx
  have sp := Real.sin_nonneg_of_nonneg_of_le_pi (x := (s/2)*x) (mul_nonneg hk.1 hx.1)
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hk.2) hx.1,hx.2,Real.pi_pos])
  have b := mul_self_le_mul_self sp a
  rw [show s*(π/2)=2*(s/2*(π/2)) by ring, show s*x=2*(s/2*x) by ring,
    Real.cos_two_mul_eq_one_sub, Real.cos_two_mul_eq_one_sub]
  nlinarith [b, Real.sin_sq_add_cos_sq x, congrArg (fun v : ℝ => v*(sin (s/2*(π/2)))^2) (Real.sin_sq_add_cos_sq x)]
noncomputable def normalCoeff : ℝ := 1 - 1/(amplitude 0)^2

theorem normalCoeff_nonneg : 0 ≤ normalCoeff := by
  have h := amplitude_ge_one (x := 0) (by norm_num)
  unfold normalCoeff
  have hp : 0 < amplitude 0 ^ 2 := by positivity
  apply sub_nonneg.mpr
  apply (div_le_iff₀ hp).mpr
  nlinarith

theorem normalCoeff_le_one : normalCoeff ≤ 1 := by
  unfold normalCoeff
  exact sub_le_self _ (by positivity)

theorem modulated_normal_at_zero : modulated normalCoeff 0 = 1 := by
  have h := amplitude_ge_one (x := 0) (by norm_num)
  simp only [modulated, normalCoeff, witness, mul_zero, Real.cos_zero, one_pow, mul_one]
  field_simp [show amplitude 0 ≠ 0 by linarith]
  ring

private theorem amplitude_chord {x : ℝ} (hx : |x| ≤ 1/2) :
    1 + (amplitude 0-1)*(cos (π*x))^2 ≤ amplitude x := by
  let c : ℝ := (cos (π*x))^2
  have c0 : 0 ≤ c := sq_nonneg _
  have c1 : c ≤ 1 := by dsimp [c]; nlinarith [Real.sin_sq_add_cos_sq (π*x),sq_nonneg (sin (π*x))]
  let B (t : ℝ) := 2*cos (π*t)*cos (2*π*t*(1/2))
  let U (t : ℝ) := 2*cos (π*t)*cos (2*π*t*0)
  let X (t : ℝ) := 2*cos (π*t)*cos (2*π*t*x)
  have hb : IntervalIntegrable B volume (-(1/2:ℝ)) (1/2) := Continuous.intervalIntegrable (by dsimp [B]; fun_prop) _ _
  have hu : IntervalIntegrable U volume (-(1/2:ℝ)) (1/2) := Continuous.intervalIntegrable (by dsimp [U]; fun_prop) _ _
  have hX : IntervalIntegrable X volume (-(1/2:ℝ)) (1/2) := Continuous.intervalIntegrable (by dsimp [X]; fun_prop) _ _
  have e (t : ℝ) (ht : t ∈ Icc (-(1/2:ℝ)) (1/2)) : (1-c)*B t+c*U t ≤ X t := by
    have tt : |t| ≤ 1/2 := abs_le.mpr ht
    have ss : 2*|t| ∈ Icc 0 1 := ⟨by positivity,by linarith⟩
    have xx : π*|x| ∈ Icc 0 (π/2) := ⟨by positivity,by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx)]⟩
    have e := cosine_chord ss xx
    rw [show 2*|t| * (π/2) = |π*t| by rw [abs_mul, abs_of_pos Real.pi_pos]; ring,
      show 2*|t| * (π*|x|) = |2*π*t*x| by simp only [abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ)<2)]; ring,
      show π*|x| = |π*x| by simp [abs_mul,abs_of_pos Real.pi_pos],
      Real.cos_abs, Real.cos_abs, Real.cos_abs] at e
    have cp : 0 ≤ cos (π*t) := Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht.1)],
       by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht.2)]⟩
    have h := mul_le_mul_of_nonneg_left e (show 0 ≤ 2*cos (π*t) by positivity)
    dsimp [B,U,X,c]
    rw [show 2*π*t*(1/2) = π*t by ring, mul_zero, Real.cos_zero]
    nlinarith [h]
  have eb := intervalIntegral.integral_mono_on (by norm_num : -(1/2:ℝ) ≤ 1/2)
    ((hb.const_mul (1-c)).add (hu.const_mul c)) hX e
  rw [intervalIntegral.integral_add (hb.const_mul (1-c)) (hu.const_mul c),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at eb
  change (1-c)*(∫ t in (-(1/2:ℝ))..(1/2), B t) + c*(∫ t in (-(1/2:ℝ))..(1/2), U t) ≤
    ∫ t in (-(1/2:ℝ))..(1/2), X t at eb
  dsimp only [B,U,X] at eb
  rw [← amplitude_interval (1/2), ← amplitude_interval 0, ← amplitude_interval x] at eb
  have he := amplitude_ge_one (x := 1/2) (by norm_num)
  change 1 + (amplitude 0-1)*c ≤ amplitude x
  nlinarith [mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr he)]

theorem modulated_normal_ge_one {x : ℝ} (hx : |x| ≤ 1/2) : 1 ≤ modulated normalCoeff x := by
  let M := amplitude 0
  let c := (Real.cos (Real.pi*x))^2
  have hM : 1 ≤ M := amplitude_ge_one (x := 0) (by norm_num)
  have hp : 0 < M^2 := by positivity
  have c0 : 0 ≤ c := sq_nonneg _
  have c1 : c ≤ 1 := by dsimp [c]; nlinarith [Real.sin_sq_add_cos_sq (π*x),sq_nonneg (sin (π*x))]
  have e : 1+(M-1)*c ≤ amplitude x := amplitude_chord hx
  have sq := pow_le_pow_left₀ (show 0 ≤ 1+(M-1)*c by positivity) e 2
  have nn : 0 ≤ 1-(1-1/M^2)*c := by
    have := normalCoeff_le_one
    change (1-1/M^2) ≤ 1 at this
    nlinarith [mul_nonneg (sub_nonneg.mpr this) c0]
  change 1 ≤ (amplitude x)^2 * (1-(1-1/M^2)*c)
  apply le_trans _ (mul_le_mul_of_nonneg_right sq nn)
  have hh : 0 ≤ c*(1-c)*(M-1)^2*((M^2-1)*c+2*M+1) := by
    have hm2 : 0 ≤ M^2-1 := by nlinarith
    exact mul_nonneg (mul_nonneg (mul_nonneg c0 (sub_nonneg.mpr c1)) (sq_nonneg _)) (by positivity)
  field_simp
  nlinarith only [hh]
theorem normalized_admissible : Admissible (modulated normalCoeff) := by
  let a := normalCoeff
  have hs : spectrum (modulated a) = fun x => (modulatedKernel a x : ℂ) := funext (fourier_modulated a)
  refine ⟨modulated_neg a, modulated_nonneg normalCoeff_nonneg normalCoeff_le_one, ?_,
    modulated_integrable normalCoeff_nonneg normalCoeff_le_one,
    modulated_memLp_two normalCoeff_nonneg normalCoeff_le_one, hs ▸ (modulatedKernel_integrable a).ofReal, ?_⟩
  · intro x hx
    exact modulated_normal_ge_one (abs_le.mpr hx)
  · rw [hs]
    exact (Complex.continuous_ofReal.comp (continuous_modulatedKernel a)).memLp_of_hasCompactSupport
      ((compact_modulatedKernel a).comp_left (show ((0:ℝ):ℂ) = 0 by simp))

theorem normalized_variation : VariationAtMost (spectrum (modulated normalCoeff)) 4 := by
  intro u hu n
  simpa only [spectrum, fourier_modulated] using
    modulated_variation_bound normalCoeff_nonneg normalCoeff_le_one u hu n

end
end OMA.S_mo_432272

open OMA.S_mo_432272

theorem OMA.solution : type_of% @OMA.S_mo_432272.main := by
  refine ⟨⟨⟨witness, witness_admissible, witness_variation⟩, ?_⟩,
    modulated normalCoeff, continuous_modulated _, normalized_admissible,
    modulated_normal_at_zero, normalized_variation⟩
  rintro B ⟨f, hf, hv⟩
  exact variation_lower hf hv
