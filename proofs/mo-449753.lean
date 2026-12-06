import OMAStatements.S_mo_449753

/-!
# Proof of MathOverflow 449753: Compact Embedding of H¹(0, +∞)

We take the weight `w x := 1 / ((x : ℝ) + 1)` on `HalfLine = Set.Ici (0 : ℝ)`, giving
`J u x := u x / (x + 1)`.
1. From `SobolevPair u g`, `MemLp.integrable_sq` and Cauchy-Schwarz over `[x, y]` give
   `|u y - u x| ≤ Real.sqrt (y - x) * G₂`, hence `u` is continuous and bounded on `HalfLine`
   by `|u x| ≤ U₂ + G₂ = sobolevNorm u g`.
2. Since `0 < w x ≤ 1`, `J u` is bounded continuous with `‖J u‖ ≤ sobolevNorm u g`, and `J` is
   injective because `w x > 0` everywhere.
3. Under the homeomorphic compactification `φ : HalfLine → [0, 1]`, `φ(x) = x / (x + 1)`, each
   `J u` extends continuously by `0` at `1` to `F u ∈ [0, 1] →ᵇ ℝ`. On the norm-`R` ball,
   `{F u}` is uniformly bounded by `R` and equicontinuous on `[0, 1]` (using `|F u t| ≤ R(1-t)`
   near `t = 1` and `√(x₂ - x₁)` away from `1`).
4. Arzelà-Ascoli on `[0, 1] →ᵇ ℝ` gives compactness of `closure (F '' B_R)`, and pulling back
   along the continuous map `f ↦ f ∘ φ` embeds `closure (J '' B_R)` as a closed subset of the
   compact image, hence compact.
-/

open Set MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

namespace MO449753

private lemma eLpNorm_two_eq_sqrt {f : ℝ → ℝ} {μ : Measure ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ t, (f t) ^ 2 ∂μ) := by
  have hsq_int : Integrable (fun t => (f t) ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hf.integrable_sq
  have hl : eLpNorm f 2 μ = (∫⁻ t, ENNReal.ofReal ((f t) ^ 2) ∂μ) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    refine lintegral_congr fun t => ?_
    rw [Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (x := |f t|) (p := 2) (abs_nonneg _) (by norm_num)]
    simp only [Real.rpow_two, sq_abs]
  have hlint : ∫⁻ t, ENNReal.ofReal ((f t) ^ 2) ∂μ = ENNReal.ofReal (∫ t, (f t) ^ 2 ∂μ) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t => sq_nonneg _)
      hsq_int.aestronglyMeasurable, ENNReal.ofReal_toReal]
    exact ne_top_of_lt (by
      simpa only [HasFiniteIntegral, Real.enorm_of_nonneg (sq_nonneg _)] using
        hsq_int.hasFiniteIntegral)
  rw [hl, hlint, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun t => sq_nonneg _),
    ← Real.sqrt_eq_rpow]

private lemma integrableOn_Ioc_of_memLp {f : ℝ → ℝ} (hf : MemLp f 2 OMA.S_mo_449753.halfVolume)
    {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn f (Ioc a b) volume ∧ IntegrableOn (fun t => (f t) ^ 2) (Ioc a b) volume := by
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_le_of_lt ha ht.1
  have hf_res : MemLp f 2 (volume.restrict (Ioc a b)) :=
    hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1 : IntegrableOn f (Ioc a b) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
    exact hf_res.integrable (by norm_num)
  have h2 : IntegrableOn (fun t => (f t) ^ 2) (Ioc a b) volume := by
    have hsq : Integrable (fun t => (f t) ^ 2) (volume.restrict (Ioc a b)) := by
      simpa only [Real.norm_eq_abs, sq_abs] using hf_res.integrable_sq
    exact hsq
  exact ⟨h1, h2⟩

private lemma cauchy_schwarz_Ioc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h1 : IntegrableOn f (Ioc a b) volume)
    (h2 : IntegrableOn (fun t => (f t) ^ 2) (Ioc a b) volume) :
    ∫ t in Ioc a b, |f t| ≤ Real.sqrt (b - a) * Real.sqrt (∫ t in Ioc a b, (f t) ^ 2) := by
  let L : ℝ := ∫ t in Ioc a b, |f t|
  let Q : ℝ := ∫ t in Ioc a b, (f t) ^ 2
  have hL_nn : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  have hQ_nn : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ s : ℝ, 0 ≤ s → 2 * s * L ≤ s ^ 2 * (b - a) + Q := by
    intro s hs
    have hpt : ∀ t, 2 * s * |f t| ≤ s ^ 2 + (f t) ^ 2 := fun t => by
      nlinarith [sq_nonneg (s - |f t|), sq_abs (f t)]
    have hint1 : IntegrableOn (fun t => 2 * s * |f t|) (Ioc a b) volume :=
      (h1.abs).const_mul (2 * s)
    have hint_c : IntegrableOn (fun _ => s ^ 2) (Ioc a b) volume :=
      integrableOn_const (hs := by simp)
    have hint2 : IntegrableOn (fun t => s ^ 2 + (f t) ^ 2) (Ioc a b) volume :=
      hint_c.add h2
    have hle := setIntegral_mono hint1 hint2 hpt
    rw [integral_const_mul, integral_add hint_c h2,
      setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul, mul_comm (b - a)] at hle
    exact hle
  by_cases hba : a = b
  · subst hba; simp
  · have hlen : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab hba)
    by_cases hQ0 : Q = 0
    · by_contra hgt
      push Not at hgt
      have hL_pos : 0 < L := by
        have : Real.sqrt (b - a) * Real.sqrt Q = 0 := by rw [hQ0, Real.sqrt_zero, mul_zero]
        linarith
      let s := (b - a)⁻¹ * L
      have hs : 0 ≤ s := mul_nonneg (inv_nonneg.mpr hlen.le) hL_pos.le
      have hq := hquad s hs
      rw [hQ0, add_zero] at hq
      have h_lhs : s ^ 2 * (b - a) = L ^ 2 / (b - a) := by dsimp [s]; field_simp [hlen.ne']
      have h_rhs : 2 * s * L = 2 * (L ^ 2 / (b - a)) := by dsimp [s]; field_simp [hlen.ne']
      have hdiv : 0 < L ^ 2 / (b - a) := div_pos (sq_pos_of_pos hL_pos) hlen
      linarith
    · have hQ_pos : 0 < Q := lt_of_le_of_ne hQ_nn (Ne.symm hQ0)
      let s := Real.sqrt (Q / (b - a))
      have hs : 0 ≤ s := Real.sqrt_nonneg _
      have hq := hquad s hs
      have hs2 : s ^ 2 = Q / (b - a) := Real.sq_sqrt (div_nonneg hQ_nn hlen.le)
      rw [hs2, div_mul_cancel₀ _ hlen.ne'] at hq
      have h2sL : 2 * s * L ≤ 2 * Q := by linarith
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hQ_pos hlen)
      have h_le : L ≤ Q / s := (le_div_iff₀' hs_pos).mpr (by linarith)
      have h_eq : Q / s = Real.sqrt (b - a) * Real.sqrt Q := by
        rw [div_eq_iff hs_pos.ne', eq_comm]
        dsimp [s]
        rw [Real.sqrt_div hQ_nn]
        have hsb : (Real.sqrt (b - a)) ≠ 0 := (Real.sqrt_pos.mpr hlen).ne'
        calc Real.sqrt (b - a) * Real.sqrt Q * (Real.sqrt Q / Real.sqrt (b - a))
            = Real.sqrt Q * Real.sqrt Q := by field_simp [hsb]
          _ = Q := Real.mul_self_sqrt hQ_nn
      rwa [h_eq] at h_le

private lemma setIntegral_sq_le {f : ℝ → ℝ} (hf : MemLp f 2 OMA.S_mo_449753.halfVolume)
    {a b : ℝ} (ha : 0 ≤ a) :
    ∫ t in Ioc a b, (f t) ^ 2 ≤ (eLpNorm f 2 OMA.S_mo_449753.halfVolume).toReal ^ 2 := by
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_le_of_lt ha ht.1
  have hsq_int : Integrable (fun t => (f t) ^ 2) OMA.S_mo_449753.halfVolume := by
    simpa only [Real.norm_eq_abs, sq_abs] using hf.integrable_sq
  have hle : ∫ t in Ioc a b, (f t) ^ 2 ≤ ∫ t, (f t) ^ 2 ∂OMA.S_mo_449753.halfVolume := by
    change ∫ t in Ioc a b, (f t) ^ 2 ∂volume ≤ ∫ t in Ioi 0, (f t) ^ 2 ∂volume
    exact setIntegral_mono_set hsq_int (Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE
  rw [eLpNorm_two_eq_sqrt hf, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact hle

private lemma sobolev_diff_bound {u : OMA.S_mo_449753.HalfLine → ℝ} {g : ℝ → ℝ}
    (hpair : OMA.S_mo_449753.SobolevPair u g) {x y : OMA.S_mo_449753.HalfLine} (hxy : x ≤ y) :
    |u y - u x| ≤ Real.sqrt ((y : ℝ) - (x : ℝ)) * (eLpNorm g 2 OMA.S_mo_449753.halfVolume).toReal := by
  rw [hpair.2.2 x y hxy, intervalIntegral.integral_of_le hxy]
  obtain ⟨h1, h2⟩ := integrableOn_Ioc_of_memLp hpair.2.1 x.2
  calc |∫ t in Ioc (x : ℝ) (y : ℝ), g t|
      ≤ ∫ t in Ioc (x : ℝ) (y : ℝ), |g t| := abs_integral_le_integral_abs
    _ ≤ Real.sqrt ((y : ℝ) - (x : ℝ)) * Real.sqrt (∫ t in Ioc (x : ℝ) (y : ℝ), (g t) ^ 2) :=
        cauchy_schwarz_Ioc hxy h1 h2
    _ ≤ Real.sqrt ((y : ℝ) - (x : ℝ)) * (eLpNorm g 2 OMA.S_mo_449753.halfVolume).toReal := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        have hsq := setIntegral_sq_le (b := (y : ℝ)) hpair.2.1 x.2
        calc Real.sqrt (∫ t in Ioc (x : ℝ) (y : ℝ), (g t) ^ 2)
            ≤ Real.sqrt ((eLpNorm g 2 OMA.S_mo_449753.halfVolume).toReal ^ 2) :=
              Real.sqrt_le_sqrt hsq
          _ = (eLpNorm g 2 OMA.S_mo_449753.halfVolume).toReal :=
              Real.sqrt_sq ENNReal.toReal_nonneg

private lemma sobolev_pointwise_bound {u : OMA.S_mo_449753.HalfLine → ℝ} {g : ℝ → ℝ}
    (hpair : OMA.S_mo_449753.SobolevPair u g) (x : OMA.S_mo_449753.HalfLine) :
    |u x| ≤ OMA.S_mo_449753.sobolevNorm u g := by
  let U₂ := (eLpNorm (OMA.S_mo_449753.extendZero u) 2 OMA.S_mo_449753.halfVolume).toReal
  let G₂ := (eLpNorm g 2 OMA.S_mo_449753.halfVolume).toReal
  have hG₂_nn : 0 ≤ G₂ := ENNReal.toReal_nonneg
  have hx0 : (0 : ℝ) ≤ x := x.2
  have hx1 : (0 : ℝ) ≤ (x : ℝ) + 1 := by linarith
  have h1 : ∀ y ∈ Ioc (x : ℝ) ((x : ℝ) + 1),
      |u x| ≤ |OMA.S_mo_449753.extendZero u y| + G₂ := by
    intro y hy
    have hy0 : 0 ≤ y := le_trans x.2 hy.1.le
    let y' : OMA.S_mo_449753.HalfLine := ⟨y, hy0⟩
    have hxy' : x ≤ y' := hy.1.le
    have hdiff := sobolev_diff_bound hpair hxy'
    have hsqrt : Real.sqrt (y - (x : ℝ)) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [hy.2])
    have hext : OMA.S_mo_449753.extendZero u y = u y' := by
      simp [OMA.S_mo_449753.extendZero, hy0, y']
    rw [hext]
    have h2 : |u y'| + Real.sqrt (y - (x : ℝ)) * G₂ ≤ |u y'| + 1 * G₂ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hsqrt hG₂_nn)
    calc |u x| = |u y' - (u y' - u x)| := by ring_nf
      _ ≤ |u y'| + |u y' - u x| := abs_sub _ _
      _ ≤ |u y'| + Real.sqrt (y - (x : ℝ)) * G₂ := add_le_add le_rfl hdiff
      _ ≤ |u y'| + 1 * G₂ := h2
      _ = |u y'| + G₂ := by ring
  obtain ⟨hu1, hu2⟩ := integrableOn_Ioc_of_memLp (b := (x : ℝ) + 1) hpair.1 x.2
  have hint_const : IntegrableOn (fun _ => |u x|) (Ioc (x : ℝ) ((x : ℝ) + 1)) volume :=
    integrableOn_const (hs := by simp)
  have hint_G : IntegrableOn (fun _ => G₂) (Ioc (x : ℝ) ((x : ℝ) + 1)) volume :=
    integrableOn_const (hs := by simp)
  have hint_rhs : IntegrableOn (fun y => |OMA.S_mo_449753.extendZero u y| + G₂)
      (Ioc (x : ℝ) ((x : ℝ) + 1)) volume :=
    hu1.abs.add hint_G
  have hmono := setIntegral_mono_on hint_const hint_rhs measurableSet_Ioc h1
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
    show (x : ℝ) + 1 - (x : ℝ) = 1 by ring, one_smul] at hmono
  rw [integral_add hu1.abs hint_G,
    setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
    show (x : ℝ) + 1 - (x : ℝ) = 1 by ring, smul_eq_mul, one_mul] at hmono
  have hcs := cauchy_schwarz_Ioc (by linarith : (x : ℝ) ≤ (x : ℝ) + 1) hu1 hu2
  rw [show (x : ℝ) + 1 - (x : ℝ) = 1 by ring, Real.sqrt_one, one_mul] at hcs
  have hsq_u := setIntegral_sq_le (b := (x : ℝ) + 1) hpair.1 x.2
  have hU_le : Real.sqrt (∫ t in Ioc (x : ℝ) ((x : ℝ) + 1), (OMA.S_mo_449753.extendZero u t) ^ 2) ≤ U₂ := by
    calc Real.sqrt _ ≤ Real.sqrt (U₂ ^ 2) := Real.sqrt_le_sqrt hsq_u
      _ = U₂ := Real.sqrt_sq ENNReal.toReal_nonneg
  calc |u x| ≤ (∫ y in Ioc (x : ℝ) ((x : ℝ) + 1), |OMA.S_mo_449753.extendZero u y|) + G₂ := hmono
    _ ≤ U₂ + G₂ := add_le_add (hcs.trans hU_le) le_rfl

private lemma sobolev_continuous {u : OMA.S_mo_449753.HalfLine → ℝ} {g : ℝ → ℝ}
    (hpair : OMA.S_mo_449753.SobolevPair u g) : Continuous u := by
  rw [Metric.continuous_iff]
  intro x ε hε
  let G₂ := (eLpNorm g 2 OMA.S_mo_449753.halfVolume).toReal
  have hG₂ : 0 ≤ G₂ := ENNReal.toReal_nonneg
  let δ := (ε / (G₂ + 1)) ^ 2
  refine ⟨δ, sq_pos_of_pos (div_pos hε (by linarith)), fun y hy => ?_⟩
  rw [Real.dist_eq]
  have hxy : |(y : ℝ) - (x : ℝ)| < δ := hy
  by_cases hle : x ≤ y
  · have hxy_le : (x : ℝ) ≤ (y : ℝ) := hle
    have hdiff := sobolev_diff_bound hpair hle
    have hsqrt : Real.sqrt ((y : ℝ) - (x : ℝ)) < ε / (G₂ + 1) := by
      rw [← Real.sqrt_sq (div_pos hε (by linarith)).le]
      exact Real.sqrt_lt_sqrt (sub_nonneg.mpr hxy_le) (by
        have := hxy; rwa [abs_of_nonneg (sub_nonneg.mpr hxy_le)] at this)
    calc |u y - u x| ≤ Real.sqrt ((y : ℝ) - (x : ℝ)) * G₂ := hdiff
      _ ≤ (ε / (G₂ + 1)) * G₂ := mul_le_mul_of_nonneg_right hsqrt.le hG₂
      _ < (ε / (G₂ + 1)) * (G₂ + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by linarith))
      _ = ε := div_mul_cancel₀ ε (by linarith)
  · have hyx : y ≤ x := le_of_not_ge hle
    have hyx_le : (y : ℝ) ≤ (x : ℝ) := hyx
    have hdiff := sobolev_diff_bound hpair hyx
    have hsqrt : Real.sqrt ((x : ℝ) - (y : ℝ)) < ε / (G₂ + 1) := by
      rw [← Real.sqrt_sq (div_pos hε (by linarith)).le]
      exact Real.sqrt_lt_sqrt (sub_nonneg.mpr hyx_le) (by
        have := hxy; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx_le)] at this; exact this)
    rw [abs_sub_comm]
    calc |u x - u y| ≤ Real.sqrt ((x : ℝ) - (y : ℝ)) * G₂ := hdiff
      _ ≤ (ε / (G₂ + 1)) * G₂ := mul_le_mul_of_nonneg_right hsqrt.le hG₂
      _ < (ε / (G₂ + 1)) * (G₂ + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by linarith))
      _ = ε := div_mul_cancel₀ ε (by linarith)

private noncomputable def weight (x : OMA.S_mo_449753.HalfLine) : ℝ :=
  1 / ((x : ℝ) + 1)

private lemma weight_continuous : Continuous weight :=
  continuous_const.div (continuous_subtype_val.add continuous_const)
    fun x => by have hx0 : (0 : ℝ) ≤ x := x.2; linarith

private lemma weight_pos (x : OMA.S_mo_449753.HalfLine) : 0 < weight x :=
  div_pos one_pos (by have hx0 : (0 : ℝ) ≤ x := x.2; linarith)

private lemma weight_le_one (x : OMA.S_mo_449753.HalfLine) : weight x ≤ 1 := by
  have hx0 : (0 : ℝ) ≤ x := x.2
  exact (div_le_one (by linarith)).mpr (by linarith)

private noncomputable def compactLift (u : OMA.S_mo_449753.Sobolev) : Set.Icc (0 : ℝ) 1 → ℝ :=
  fun t => if (t : ℝ) < 1 then
    u.1 ⟨(t : ℝ) / (1 - (t : ℝ)), div_nonneg t.2.1 (sub_nonneg.mpr t.2.2)⟩ * (1 - (t : ℝ))
  else 0

private lemma compactLift_bound (u : OMA.S_mo_449753.Sobolev) {g : ℝ → ℝ}
    (hg : OMA.S_mo_449753.SobolevPair u.1 g) (t : Set.Icc (0 : ℝ) 1) :
    |compactLift u t| ≤ OMA.S_mo_449753.sobolevNorm u.1 g * (1 - (t : ℝ)) := by
  by_cases ht : (t : ℝ) < 1
  · simp only [compactLift, ht, ite_true, abs_mul, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
    exact mul_le_mul_of_nonneg_right (sobolev_pointwise_bound hg _) (sub_nonneg.mpr t.2.2)
  · have ht1 : (t : ℝ) = 1 := le_antisymm t.2.2 (le_of_not_gt ht)
    simp [compactLift, ht1]

private lemma compactLift_equicontinuous (R : ℝ) :
    Equicontinuous (fun (u : {u : OMA.S_mo_449753.Sobolev //
        ∃ g, OMA.S_mo_449753.SobolevPair u.1 g ∧ OMA.S_mo_449753.sobolevNorm u.1 g ≤ R}) =>
      compactLift u.1) := by
  intro t U hU
  rcases Metric.mem_uniformity_dist.mp hU with ⟨ε, hε, hεU⟩
  let R' := max R 0 + 1
  have hR' : 0 < R' := by positivity
  let η : ℝ := ε / (4 * R')
  have hη : 0 < η := div_pos hε (by positivity)
  let δ : ℝ := min (η / 2) (min (ε / (4 * R')) (η ^ 2 * ε ^ 2 / (32 * R' ^ 2)))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (div_pos hε (by positivity)) (by positivity))
  refine Filter.mem_of_superset (Metric.ball_mem_nhds t hδ) fun s hst ⟨u, g, hg, hnorm⟩ => ?_
  apply hεU
  have hnorm' : OMA.S_mo_449753.sobolevNorm u.1 g ≤ R' :=
    hnorm.trans (le_trans (le_max_left _ _) (lt_add_one _).le)
  have hG₂ : (eLpNorm g 2 OMA.S_mo_449753.halfVolume).toReal ≤ R' := by
    have : 0 ≤ (eLpNorm (OMA.S_mo_449753.extendZero u.1) 2 OMA.S_mo_449753.halfVolume).toReal :=
      ENNReal.toReal_nonneg
    dsimp [OMA.S_mo_449753.sobolevNorm] at hnorm'
    linarith
  have hpt : ∀ a, |compactLift u a| ≤ R' * (1 - (a : ℝ)) := fun a =>
    (compactLift_bound u hg a).trans (mul_le_mul_of_nonneg_right hnorm' (sub_nonneg.mpr a.2.2))
  have pair_le : ∀ {a b : Set.Icc (0 : ℝ) 1}, (a : ℝ) ≤ (b : ℝ) → dist a b < δ →
      |compactLift u b - compactLift u a| < ε := by
    intro a b hab hdist
    have hba : (b : ℝ) - (a : ℝ) < δ := by
      rwa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at hdist
    by_cases ha_near : 1 - (a : ℝ) ≤ η
    · have hb_near : 1 - (b : ℝ) ≤ η := by linarith
      calc |compactLift u b - compactLift u a|
          ≤ |compactLift u b| + |compactLift u a| := abs_sub _ _
        _ ≤ R' * (1 - (b : ℝ)) + R' * (1 - (a : ℝ)) := add_le_add (hpt b) (hpt a)
        _ ≤ R' * η + R' * η := add_le_add (mul_le_mul_of_nonneg_left hb_near hR'.le)
            (mul_le_mul_of_nonneg_left ha_near hR'.le)
        _ = ε / 2 := by dsimp [η]; field_simp [hR'.ne']; ring
        _ < ε := half_lt_self hε
    · have ha_far : η < 1 - (a : ℝ) := lt_of_not_ge ha_near
      have hδ1 : δ ≤ η / 2 := min_le_left _ _
      have hb_far : η / 2 < 1 - (b : ℝ) := by linarith
      have ha1 : (a : ℝ) < 1 := by linarith
      have hb1 : (b : ℝ) < 1 := by linarith
      let xa : OMA.S_mo_449753.HalfLine :=
        ⟨(a : ℝ) / (1 - (a : ℝ)), div_nonneg a.2.1 (sub_nonneg.mpr a.2.2)⟩
      let xb : OMA.S_mo_449753.HalfLine :=
        ⟨(b : ℝ) / (1 - (b : ℝ)), div_nonneg b.2.1 (sub_nonneg.mpr b.2.2)⟩
      have hxa_xb : xa ≤ xb := by
        change (a : ℝ) / (1 - (a : ℝ)) ≤ (b : ℝ) / (1 - (b : ℝ))
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hdiff_x : (xb : ℝ) - (xa : ℝ) = ((b : ℝ) - (a : ℝ)) / ((1 - (a : ℝ)) * (1 - (b : ℝ))) := by
        change (b : ℝ) / (1 - (b : ℝ)) - (a : ℝ) / (1 - (a : ℝ)) = _
        field_simp [(by linarith : 1 - (a : ℝ) ≠ 0), (by linarith : 1 - (b : ℝ) ≠ 0)]
        ring
      have hdiff_u := sobolev_diff_bound hg hxa_xb
      have hua := sobolev_pointwise_bound hg xa
      have h1a : 1 - (b : ℝ) ≤ 1 := by linarith [b.2.1]
      have hden : η ^ 2 / 2 < (1 - (a : ℝ)) * (1 - (b : ℝ)) := by nlinarith
      have hxd : (xb : ℝ) - (xa : ℝ) ≤ 2 * ((b : ℝ) - (a : ℝ)) / η ^ 2 := by
        rw [hdiff_x, div_le_div_iff₀ (by positivity) (by positivity)]
        have hba_nn : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
        nlinarith
      have hδ3 : δ ≤ η ^ 2 * ε ^ 2 / (32 * R' ^ 2) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hsqrt_le : Real.sqrt ((xb : ℝ) - (xa : ℝ)) < ε / (4 * R') := by
        rw [← Real.sqrt_sq (div_pos hε (by positivity)).le]
        apply Real.sqrt_lt_sqrt (sub_nonneg.mpr hxa_xb)
        calc (xb : ℝ) - (xa : ℝ) ≤ 2 * ((b : ℝ) - (a : ℝ)) / η ^ 2 := hxd
          _ < 2 * δ / η ^ 2 := div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hη)
          _ ≤ 2 * (η ^ 2 * ε ^ 2 / (32 * R' ^ 2)) / η ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ3 (by norm_num)) (sq_nonneg _)
          _ = (ε / (4 * R')) ^ 2 := by field_simp [hη.ne', hR'.ne']; ring
      have hδ2 : δ ≤ ε / (4 * R') := le_trans (min_le_right _ _) (min_le_left _ _)
      have h_eq : compactLift u b - compactLift u a =
          (u.1 xb - u.1 xa) * (1 - (b : ℝ)) - u.1 xa * ((b : ℝ) - (a : ℝ)) := by
        simp only [compactLift, ha1, hb1, ite_true]
        ring
      rw [h_eq]
      calc |(u.1 xb - u.1 xa) * (1 - (b : ℝ)) - u.1 xa * ((b : ℝ) - (a : ℝ))|
          ≤ |(u.1 xb - u.1 xa) * (1 - (b : ℝ))| + |u.1 xa * ((b : ℝ) - (a : ℝ))| := abs_sub _ _
        _ = |u.1 xb - u.1 xa| * (1 - (b : ℝ)) + |u.1 xa| * ((b : ℝ) - (a : ℝ)) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [b.2.2] : (0 : ℝ) ≤ 1 - (b : ℝ)),
              abs_of_nonneg (sub_nonneg.mpr hab)]
        _ ≤ (Real.sqrt ((xb : ℝ) - (xa : ℝ)) * (eLpNorm g 2 OMA.S_mo_449753.halfVolume).toReal) * 1 +
            R' * ((b : ℝ) - (a : ℝ)) :=
            add_le_add (mul_le_mul hdiff_u h1a (by linarith)
                (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg))
              (mul_le_mul_of_nonneg_right (hua.trans hnorm') (sub_nonneg.mpr hab))
        _ ≤ ((ε / (4 * R')) * R') * 1 + R' * δ :=
            add_le_add (by nlinarith [hsqrt_le, hG₂, Real.sqrt_nonneg ((xb : ℝ) - (xa : ℝ))])
              (mul_le_mul_of_nonneg_left hba.le hR'.le)
        _ ≤ ε / 4 + ε / 4 := by
            refine add_le_add (by field_simp [hR'.ne']; linarith) ?_
            calc R' * δ ≤ R' * (ε / (4 * R')) := mul_le_mul_of_nonneg_left hδ2 hR'.le
              _ = ε / 4 := by field_simp [hR'.ne']
        _ = ε / 2 := by ring
        _ < ε := half_lt_self hε
  rw [Real.dist_eq]
  rcases le_total (s : ℝ) (t : ℝ) with hst_le | hts_le
  · exact pair_le hst_le hst
  · rw [abs_sub_comm]
    exact pair_le hts_le (by rwa [dist_comm])

private lemma compactLift_continuous (u : OMA.S_mo_449753.Sobolev) :
    Continuous (compactLift u) := by
  rcases u.2 with ⟨g, hg⟩
  have heq := compactLift_equicontinuous (OMA.S_mo_449753.sobolevNorm u.1 g)
  exact (heq.continuous ⟨u, g, hg, le_rfl⟩)

private noncomputable def compactBCF (u : OMA.S_mo_449753.Sobolev) : Set.Icc (0 : ℝ) 1 →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨compactLift u, compactLift_continuous u⟩

private noncomputable def pullbackMap :
    (Set.Icc (0 : ℝ) 1 →ᵇ ℝ) → (OMA.S_mo_449753.HalfLine →ᵇ ℝ) :=
  fun f =>
    BoundedContinuousFunction.compContinuous f
      ⟨fun x => ⟨(x : ℝ) / ((x : ℝ) + 1),
        div_nonneg x.2 (by have hx0 : (0 : ℝ) ≤ x := x.2; linarith),
        (div_le_one (by have hx0 : (0 : ℝ) ≤ x := x.2; linarith)).mpr
          (by have hx0 : (0 : ℝ) ≤ x := x.2; linarith)⟩,
        Continuous.subtype_mk (continuous_subtype_val.div
          (continuous_subtype_val.add continuous_const)
          fun x => by have hx0 : (0 : ℝ) ≤ x := x.2; change (x : ℝ) + 1 ≠ 0; linarith) _⟩

private lemma pullbackMap_continuous : Continuous pullbackMap := by
  rw [Metric.continuous_iff]
  intro f ε hε
  refine ⟨ε, hε, fun g hg => ?_⟩
  have hle : dist (pullbackMap g) (pullbackMap f) ≤ dist g f := by
    rw [dist_eq_norm, dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => ?_
    exact (g - f).norm_coe_le_norm _
  exact lt_of_le_of_lt hle hg

private lemma embed_apply_eq (u : OMA.S_mo_449753.Sobolev) (x : OMA.S_mo_449753.HalfLine) :
    pullbackMap (compactBCF u) x = weight x * u.1 x := by
  have hx0 : (0 : ℝ) ≤ x := x.2
  have hlt : (x : ℝ) / ((x : ℝ) + 1) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  have heq1 : 1 - (x : ℝ) / ((x : ℝ) + 1) = weight x := by
    dsimp [weight]; field_simp [(by linarith : (x : ℝ) + 1 ≠ 0)]; ring
  have heq2 : ((x : ℝ) / ((x : ℝ) + 1)) / (1 - (x : ℝ) / ((x : ℝ) + 1)) = (x : ℝ) := by
    field_simp [(by linarith : (x : ℝ) + 1 ≠ 0)]; ring
  change compactLift u _ = weight x * u.1 x
  dsimp [compactLift]
  rw [if_pos hlt]
  have harg : (⟨((x : ℝ) / ((x : ℝ) + 1)) / (1 - (x : ℝ) / ((x : ℝ) + 1)),
      div_nonneg (div_nonneg hx0 (by linarith)) (sub_nonneg.mpr hlt.le)⟩ :
      OMA.S_mo_449753.HalfLine) = x := Subtype.ext heq2
  rw [harg, heq1, mul_comm]

end MO449753

theorem OMA.solution : type_of% @OMA.S_mo_449753.main := by
  let w : OMA.S_mo_449753.HalfLine → ℝ := MO449753.weight
  let J : OMA.S_mo_449753.Sobolev → OMA.S_mo_449753.HalfLine →ᵇ ℝ := fun u =>
    let g := Classical.choose u.2
    let hg := Classical.choose_spec u.2
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => w x * u.1 x, MO449753.weight_continuous.mul (MO449753.sobolev_continuous hg)⟩
      (2 * OMA.S_mo_449753.sobolevNorm u.1 g) fun x y => by
        rw [Real.dist_eq]
        have hbd : ∀ z, |w z * u.1 z| ≤ OMA.S_mo_449753.sobolevNorm u.1 g := fun z => by
          rw [abs_mul, abs_of_pos (MO449753.weight_pos z)]
          calc w z * |u.1 z| ≤ 1 * |u.1 z| :=
                mul_le_mul_of_nonneg_right (MO449753.weight_le_one z) (abs_nonneg _)
            _ = |u.1 z| := one_mul _
            _ ≤ OMA.S_mo_449753.sobolevNorm u.1 g := MO449753.sobolev_pointwise_bound hg z
        calc |w x * u.1 x - w y * u.1 y| ≤ |w x * u.1 x| + |w y * u.1 y| := abs_sub _ _
          _ ≤ OMA.S_mo_449753.sobolevNorm u.1 g + OMA.S_mo_449753.sobolevNorm u.1 g :=
              add_le_add (hbd x) (hbd y)
          _ = 2 * OMA.S_mo_449753.sobolevNorm u.1 g := by ring
  refine ⟨w, J, MO449753.weight_continuous, MO449753.weight_pos, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro u₁ u₂ heq
    apply Subtype.ext
    ext x
    have hx := congrArg (fun f => f x) heq
    change w x * u₁.1 x = w x * u₂.1 x at hx
    exact mul_left_cancel₀ (MO449753.weight_pos x).ne' hx
  · intro u g hg
    rw [← dist_zero_right (J u), BoundedContinuousFunction.dist_le (by
      dsimp [OMA.S_mo_449753.sobolevNorm]
      exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    intro x
    change dist (w x * u.1 x) 0 ≤ OMA.S_mo_449753.sobolevNorm u.1 g
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (MO449753.weight_pos x)]
    calc w x * |u.1 x| ≤ 1 * |u.1 x| :=
          mul_le_mul_of_nonneg_right (MO449753.weight_le_one x) (abs_nonneg _)
      _ = |u.1 x| := one_mul _
      _ ≤ OMA.S_mo_449753.sobolevNorm u.1 g := MO449753.sobolev_pointwise_bound hg x
  · intro R
    let F_img : Set (Set.Icc (0 : ℝ) 1 →ᵇ ℝ) :=
      (fun u : {u : OMA.S_mo_449753.Sobolev //
        ∃ g, OMA.S_mo_449753.SobolevPair u.1 g ∧ OMA.S_mo_449753.sobolevNorm u.1 g ≤ R} =>
        MO449753.compactBCF u.1) '' Set.univ
    have hF_cpct : IsCompact (closure F_img) := by
      refine BoundedContinuousFunction.arzela_ascoli
        (Set.Icc (-(max R 0)) (max R 0)) isCompact_Icc F_img ?_ ?_
      · intro f t hf
        rcases hf with ⟨⟨u, g, hg, hnorm⟩, _, rfl⟩
        have hb := (MO449753.compactLift_bound u hg t).trans
          (mul_le_mul_of_nonneg_right (hnorm.trans (le_max_left R 0)) (sub_nonneg.mpr t.2.2))
        have h1 : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
        have hle : |MO449753.compactLift u t| ≤ max R 0 :=
          hb.trans (mul_le_of_le_one_right (le_max_right R 0) h1)
        exact abs_le.mp hle
      · intro t U hU
        exact (MO449753.compactLift_equicontinuous R t U hU).mono fun s hs f => by
          rcases f.2 with ⟨u, _, hu⟩
          dsimp
          rw [← hu]
          exact hs u
    have h_img_cpct : IsCompact (MO449753.pullbackMap '' closure F_img) :=
      hF_cpct.image MO449753.pullbackMap_continuous
    have h_sub : J '' {u | ∃ g, OMA.S_mo_449753.SobolevPair u.1 g ∧
        OMA.S_mo_449753.sobolevNorm u.1 g ≤ R} ⊆ MO449753.pullbackMap '' closure F_img := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨MO449753.compactBCF u, subset_closure ⟨⟨u, hu⟩, Set.mem_univ _, rfl⟩, ?_⟩
      ext x
      exact MO449753.embed_apply_eq u x
    exact h_img_cpct.of_isClosed_subset isClosed_closure
      (closure_minimal h_sub h_img_cpct.isClosed)
