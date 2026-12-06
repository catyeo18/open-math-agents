import OMAStatements.S_mo_360529

/-!
# Proof of MathOverflow 360529 (Fourier transforms of step functions lie in L^p for p > 1)

Every finite linear combination `f = ∑ i ∈ s, (Ioc (a i) (b i)).indicator (fun _ => c i)` is
integrable, so by linearity of the Fourier transform and finite induction (`MemLp.zero`, `MemLp.add`)
it suffices to prove `MemLp (𝓕 ((Ioc a b).indicator (fun _ => c))) (ENNReal.ofReal p)` for a single
interval `Ioc a b` and `1 < p`.

When `a < b`, the Fourier transform `F ξ = ∫ x in a..b, exp (-2 * π * I * ξ * x) * c` is
continuous (`VectorFourier.fourierIntegral_continuous`), bounded uniformly on `[-1, 1]`, and
bounded for `ξ ≠ 0` by `(‖c‖ / π) / |ξ|` via `integral_exp_mul_complex` (giving integrability of
`‖F ξ‖ ^ p` on `(-∞, -1]` and `(1, ∞)` by comparison with `|ξ| ^ (-p)` via
`integrableOn_Ioi_rpow_of_lt` since `-p < -1`).
-/

namespace OMA.P_mo_360529

open OMA.S_mo_360529 MeasureTheory Set
open scoped FourierTransform ENNReal Real

private noncomputable def box (a b : ℝ) (c : ℂ) : ℝ → ℂ :=
  (Ioc a b).indicator (fun _ => c)

private lemma integrable_box (a b : ℝ) (c : ℂ) : Integrable (box a b c) :=
  (integrableOn_const (μ := volume) measure_Ioc_lt_top.ne).integrable_indicator
    measurableSet_Ioc

private lemma fourier_box_eq (a b : ℝ) (c : ℂ) (ξ : ℝ) :
    𝓕 (box a b c) ξ =
      ∫ x in Ioc a b, Complex.exp (((-2 * π * ξ : ℝ) : ℂ) * Complex.I * x) * c := by
  have heq : 𝓕 (box a b c) ξ =
      ∫ x : ℝ, Real.fourierChar (-(ξ * x)) • box a b c x := by
    simp [Real.fourier_eq]
  rw [heq]
  have hind : (fun x : ℝ => Real.fourierChar (-(ξ * x)) • box a b c x) =
      (Ioc a b).indicator (fun x => Real.fourierChar (-(ξ * x)) • c) := by
    ext x
    by_cases hx : x ∈ Ioc a b <;> simp [box, hx]
  rw [hind, integral_indicator measurableSet_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  rw [Circle.smul_def, Real.fourierChar_apply]
  congr 2
  push_cast
  ring

private lemma norm_fourier_box_le_inv {a b : ℝ} (hab : a < b) (c : ℂ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖𝓕 (box a b c) ξ‖ ≤ (‖c‖ / π) / |ξ| := by
  rw [fourier_box_eq]
  let k : ℂ := ((-2 * π * ξ : ℝ) : ℂ) * Complex.I
  have hint_eq :
      (∫ x in Ioc a b, Complex.exp (k * x) * c) = (∫ x in a..b, Complex.exp (k * x)) * c := by
    rw [integral_mul_const, intervalIntegral.integral_of_le hab.le]
  rw [hint_eq, norm_mul]
  have hk_ne : k ≠ 0 := by
    dsimp [k]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ
  have hint_eval := integral_exp_mul_complex hk_ne (a := a) (b := b)
  rw [hint_eval, norm_div]
  have hexp_norm : ∀ t : ℝ, ‖Complex.exp (k * t)‖ = 1 := by
    intro t
    have harg : k * (t : ℂ) = (((-2 * π * ξ * t : ℝ) : ℂ) * Complex.I) := by
      dsimp [k]
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hnum : ‖Complex.exp (k * b) - Complex.exp (k * a)‖ ≤ 2 := by
    calc
      ‖Complex.exp (k * b) - Complex.exp (k * a)‖
        ≤ ‖Complex.exp (k * b)‖ + ‖Complex.exp (k * a)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [hexp_norm b, hexp_norm a]
      _ = 2 := by norm_num
  have hden : ‖k‖ = 2 * π * |ξ| := by
    dsimp [k]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos]
  have hden_pos : 0 < 2 * π * |ξ| := mul_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr hξ)
  have hdiv : ‖Complex.exp (k * b) - Complex.exp (k * a)‖ / ‖k‖ ≤ 2 / (2 * π * |ξ|) := by
    rw [hden]
    exact div_le_div_of_nonneg_right hnum hden_pos.le
  calc
    (‖Complex.exp (k * b) - Complex.exp (k * a)‖ / ‖k‖) * ‖c‖
      ≤ (2 / (2 * π * |ξ|)) * ‖c‖ := mul_le_mul_of_nonneg_right hdiv (norm_nonneg c)
    _ = (‖c‖ / π) / |ξ| := by
        field_simp

private lemma memLp_fourier_box (a b : ℝ) (c : ℂ) {p : ℝ} (hp : 1 < p) :
    MemLp (𝓕 (box a b c)) (ENNReal.ofReal p) := by
  by_cases hab : a < b
  · have hF_eq : 𝓕 (box a b c) =
        VectorFourier.fourierIntegral Real.fourierChar volume
          (LinearMap.mul ℝ ℝ) (box a b c) := by
      ext ξ
      simp only [Real.fourier_eq, VectorFourier.fourierIntegral, LinearMap.mul_apply']
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      simp [mul_comm]
    have hcont : Continuous (𝓕 (box a b c)) := by
      rw [hF_eq]
      exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (integrable_box a b c)
    have haesm : AEStronglyMeasurable (𝓕 (box a b c)) volume := hcont.aestronglyMeasurable
    have hp_pos : 0 < p := by linarith
    have hpow_cont : Continuous (fun ξ : ℝ => ‖𝓕 (box a b c) ξ‖ ^ p) :=
      hcont.norm.rpow_const (fun _ => Or.inr hp_pos.le)
    let M : ℝ := (‖c‖ / π) ^ p
    have hint_tail : IntegrableOn (fun ξ : ℝ => M * ξ ^ (-p)) (Ioi (1 / 2 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) (by norm_num : (0 : ℝ) < 1 / 2)).const_mul M
    have hbound_pos : ∀ ξ ∈ Ioi (1 : ℝ), ‖𝓕 (box a b c) ξ‖ ^ p ≤ M * ξ ^ (-p) := by
      intro ξ hξ
      have hξ1 : (1 : ℝ) < ξ := hξ
      have hξ0 : ξ ≠ 0 := by linarith
      have hinv := norm_fourier_box_le_inv hab c hξ0
      rw [abs_of_pos (by linarith : 0 < ξ)] at hinv
      have hrpow := Real.rpow_le_rpow (norm_nonneg _) hinv hp_pos.le
      have hprod : ((‖c‖ / π) / ξ) ^ p = M * ξ ^ (-p) := by
        rw [div_eq_mul_inv, Real.mul_rpow (div_nonneg (norm_nonneg c) Real.pi_pos.le)
          (inv_nonneg.mpr (by linarith : 0 ≤ ξ)), Real.inv_rpow (by linarith : 0 ≤ ξ),
          Real.rpow_neg (by linarith : 0 ≤ ξ)]
      rwa [hprod] at hrpow
    have hint_Ioi : IntegrableOn (fun ξ : ℝ => ‖𝓕 (box a b c) ξ‖ ^ p) (Ioi (1 : ℝ)) volume := by
      refine (hint_tail.mono_set (Ioi_subset_Ioi (by norm_num))).mono'
        hpow_cont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hbound_pos ξ hξ
    have hint_Ioc : IntegrableOn (fun ξ : ℝ => ‖𝓕 (box a b c) ξ‖ ^ p) (Ioc (-1 : ℝ) 1) volume :=
      hpow_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_Iic : IntegrableOn (fun ξ : ℝ => ‖𝓕 (box a b c) ξ‖ ^ p) (Iic (-1 : ℝ)) volume := by
      have hbound_neg : ∀ ξ ∈ Ioi (1 / 2 : ℝ), ‖𝓕 (box a b c) (-ξ)‖ ^ p ≤ M * ξ ^ (-p) := by
        intro ξ hξ
        have hξ_pos : 0 < ξ := by linarith [show (1 / 2 : ℝ) < ξ from hξ]
        have hinv := norm_fourier_box_le_inv hab c (neg_ne_zero.mpr hξ_pos.ne')
        rw [abs_neg, abs_of_pos hξ_pos] at hinv
        have hrpow := Real.rpow_le_rpow (norm_nonneg _) hinv hp_pos.le
        have hprod : ((‖c‖ / π) / ξ) ^ p = M * ξ ^ (-p) := by
          rw [div_eq_mul_inv, Real.mul_rpow (div_nonneg (norm_nonneg c) Real.pi_pos.le)
            (inv_nonneg.mpr hξ_pos.le), Real.inv_rpow hξ_pos.le, Real.rpow_neg hξ_pos.le]
        rwa [hprod] at hrpow
      have hint_flip : IntegrableOn (fun ξ : ℝ => ‖𝓕 (box a b c) (-ξ)‖ ^ p) (Ici (1 : ℝ)) volume := by
        refine (hint_tail.mono_set (Ici_subset_Ioi.mpr (by norm_num : (1 / 2 : ℝ) < 1))).mono'
          (hpow_cont.comp continuous_neg).aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with ξ hξ
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hbound_neg ξ (lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 1) hξ)
      have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (f := fun ξ : ℝ => ‖𝓕 (box a b c) (-ξ)‖ ^ p)
        (measurable_neg.measurableEmbedding neg_injective) (s := Ici (1 : ℝ))
      have hpre : (Neg.neg ⁻¹' Ici (1 : ℝ)) = Iic (-1 : ℝ) := by
        ext ξ
        simp
      have hfun : (fun ξ : ℝ => ‖𝓕 (box a b c) (-ξ)‖ ^ p) ∘ Neg.neg =
          fun ξ : ℝ => ‖𝓕 (box a b c) ξ‖ ^ p := by
        ext ξ
        simp
      rw [hpre, hfun] at hcomp
      exact hcomp.mpr hint_flip
    have hint_all : Integrable (fun ξ : ℝ => ‖𝓕 (box a b c) ξ‖ ^ p) volume := by
      rw [← integrableOn_univ]
      have huniv : (Set.univ : Set ℝ) = (Iic (-1 : ℝ) ∪ Ioc (-1 : ℝ) 1) ∪ Ioi (1 : ℝ) := by
        ext ξ
        simp only [mem_univ, mem_union, mem_Iic, mem_Ioc, mem_Ioi, true_iff]
        rcases le_or_gt ξ (-1) with h1 | h1
        · exact Or.inl (Or.inl h1)
        · rcases le_or_gt ξ 1 with h2 | h2
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
          · exact Or.inr h2
      rw [huniv]
      exact (hint_Iic.union hint_Ioc).union hint_Ioi
    refine ⟨haesm, ?_⟩
    have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp_pos
    have hpTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hpTop, ENNReal.toReal_ofReal hp_pos.le]
    have hhas : ∫⁻ ξ : ℝ, ‖𝓕 (box a b c) ξ‖ₑ ^ p ∂volume =
        ∫⁻ ξ : ℝ, ‖‖𝓕 (box a b c) ξ‖ ^ p‖ₑ ∂volume := by
      refine lintegral_congr fun ξ => ?_
      rw [← ofReal_norm (𝓕 (box a b c) ξ),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
        ← ofReal_norm (‖𝓕 (box a b c) ξ‖ ^ p),
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [hhas]
    exact hint_all.hasFiniteIntegral
  · have hzero : box a b c = 0 := by
      ext x
      simp [box, Ioc_eq_empty hab]
    have hfzero : 𝓕 (box a b c) = 0 := by
      rw [hzero]
      ext ξ
      simp [Real.fourier_eq]
    rw [hfzero]
    exact MemLp.zero

private lemma memLp_finset_sum_fun {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ) (q : ℝ≥0∞)
    (hg : ∀ i ∈ s, MemLp (g i) q) :
    MemLp (fun ξ => ∑ i ∈ s, g i ξ) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsum : (fun ξ => ∑ j ∈ insert i s, g j ξ) = g i + fun ξ => ∑ j ∈ s, g j ξ := by
      ext ξ
      simp [Finset.sum_insert hi]
    rw [hsum]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

private theorem memLp_fourier_step :
    ∀ {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (c : ι → ℂ)
      (f : ℝ → ℂ),
      (∀ x, f x = ∑ i ∈ s, (Ioc (a i) (b i)).indicator (fun _ => c i) x) →
      ∀ p : ℝ, 1 < p → MemLp (𝓕 f) (ENNReal.ofReal p) := by
  intro ι s a b c f hf p hp
  have hf_eq : f = fun x => ∑ i ∈ s, box (a i) (b i) (c i) x := funext hf
  have hF_eq : 𝓕 f = fun ξ => ∑ i ∈ s, 𝓕 (box (a i) (b i) (c i)) ξ := by
    ext ξ
    have h1 : 𝓕 f ξ = ∫ x : ℝ, Real.fourierChar (-(ξ * x)) • f x := by
      simp [Real.fourier_eq]
    rw [h1, hf_eq]
    have hsum : (fun x : ℝ => Real.fourierChar (-(ξ * x)) • ∑ i ∈ s, box (a i) (b i) (c i) x) =
        fun x : ℝ => ∑ i ∈ s, Real.fourierChar (-(ξ * x)) • box (a i) (b i) (c i) x := by
      ext x
      exact Finset.smul_sum
    rw [hsum, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.fourier_eq]
    · intro i _
      have hint : Integrable (box (a i) (b i) (c i)) := integrable_box (a i) (b i) (c i)
      have haesm : AEStronglyMeasurable
          (fun x : ℝ => Real.fourierChar (-(ξ * x)) • box (a i) (b i) (c i) x) volume := by
        have hcont : Continuous fun x : ℝ =>
            Complex.exp (((-2 * π * ξ : ℝ) : ℂ) * Complex.I * x) := by continuity
        refine (hcont.aestronglyMeasurable.mul hint.aestronglyMeasurable).congr ?_
        filter_upwards with x
        rw [Pi.mul_apply, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
        congr 1
        congr 1
        push_cast
        ring
      refine hint.mono haesm ?_
      filter_upwards with x
      have hnorm : ‖Real.fourierChar (-(ξ * x)) • box (a i) (b i) (c i) x‖ =
          ‖box (a i) (b i) (c i) x‖ := by
        rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, norm_mul]
        have harg : (↑(2 * π * -(ξ * x)) * Complex.I : ℂ) =
            ((2 * π * -(ξ * x) : ℝ) : ℂ) * Complex.I := by push_cast; rfl
        rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [hnorm]
  rw [hF_eq]
  exact memLp_finset_sum_fun s (fun i => 𝓕 (box (a i) (b i) (c i))) (ENNReal.ofReal p)
    fun i _ => memLp_fourier_box (a i) (b i) (c i) hp

end OMA.P_mo_360529

theorem OMA.solution : type_of% @OMA.S_mo_360529.main :=
  OMA.P_mo_360529.memLp_fourier_step
