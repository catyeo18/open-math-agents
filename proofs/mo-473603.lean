import OMAStatements.S_mo_473603

/-!
To make a strict contraction on the real line, integrate a sign function
whose two signs both occupy positive measure in every open interval.
A single translation lets its derivative compose almost everywhere with
the radial distance function, simultaneously for a countable atlas.

At a differentiability point of the distance function, measure chart
displacements with the tangent norm frozen at that point. Short paths
and chart segments give distortion arbitrarily close to one. Near-shortest
paths also supply points with radial descent arbitrarily close to unit
speed, so the differential has operator norm one.
-/

section

open Bundle MeasureTheory Manifold
open scoped ContDiff

namespace OMA.S_mo_473603

lemma volume_null_sets_measure_ne_zero {n : ℕ} {M : Type*} [MetricSpace M] [Nonempty M]
    [ChartedSpace (Model n) M] [MeasurableSpace M] (μ : Measure M)
    (hμ : HasVolumeNullSets (n := n) μ) : μ ≠ 0 := by
  intro hzero
  obtain ⟨x⟩ := ‹Nonempty M›
  let c := chartAt (Model n) x
  have hvol : (0 : Measure (Model n)) ≠ volume.restrict c.target := by
    intro he
    have hx : c x ∈ c.target := c.map_source (mem_chart_source (Model n) x)
    have hpos := c.open_target.measure_pos (volume : Measure (Model n)) ⟨c x, hx⟩
    have hmeas : (volume.restrict c.target) Set.univ = volume c.target := by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    rw [← hmeas, ← he] at hpos
    simp at hpos
  have ha := (hμ x).2
  change volume.restrict c.target ≪ Measure.map c (μ.restrict c.source) at ha
  rw [hzero, Measure.restrict_zero, Measure.map_zero] at ha
  exact hvol ((Measure.absolutelyContinuous_zero_iff.mp ha).symm)

lemma unit_mfderiv_implies_pos_dimension {n : ℕ} {M : Type*} [MetricSpace M] [Nonempty M]
    [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    [MeasurableSpace M] (μ : Measure M) (hμ : HasVolumeNullSets (n := n) μ)
    (f : M → ℝ) (hf : ∀ᵐ x ∂μ, ‖mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f x‖ = 1) :
    0 < n := by
  by_contra! hn
  have hn0 : n = 0 := by omega
  subst n
  have hne := volume_null_sets_measure_ne_zero μ hμ
  let : NeZero μ := ⟨hne⟩
  obtain ⟨x, hx⟩ := hf.exists
  have hzero : mfderiv 𝓘(ℝ, Model 0) 𝓘(ℝ, ℝ) f x = 0 := by
    ext v
    have : Subsingleton (TangentSpace 𝓘(ℝ, Model 0) x) := by
      change Subsingleton (Model 0)
      infer_instance
    have hv : v = 0 := Subsingleton.elim _ _
    simp [hv]
  have hnorm := congrArg norm hzero
  have hnorm0 : ‖(0 : TangentSpace 𝓘(ℝ, Model 0) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (f x))‖ = 0 :=
    ContinuousLinearMap.opNorm_zero
  exact zero_ne_one (hnorm0.symm.trans (hnorm.symm.trans hx))


end OMA.S_mo_473603

end

section

open Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_473603

lemma ae_shift_avoids_measurable_null
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {r : X → ℝ} (hr : Measurable r) {N : Set ℝ} (hN : MeasurableSet N)
    (hn : (volume : Measure ℝ) N = 0) :
    ∀ᵐ t : ℝ, ∀ᵐ x ∂μ, r x + t ∉ N := by
  have hm : MeasurableSet {p : ℝ × X | r p.2 + p.1 ∉ N} :=
    (hN.preimage ((hr.comp measurable_snd).add measurable_fst)).compl
  apply (Measure.ae_ae_comm (μ := volume) (ν := μ) hm).mpr
  apply Eventually.of_forall
  intro x
  have hAE : ∀ᵐ t : ℝ, t ∉ N := ae_iff.mpr (by simpa using hn)
  exact (quasiMeasurePreserving_add_left (volume : Measure ℝ) (r x)).ae hAE

end OMA.S_mo_473603

end

section

open Filter MeasureTheory Set
open scoped Topology

namespace OMA.S_mo_473603

noncomputable def signedDensity (A : Set ℝ) (x : ℝ) : ℝ :=
  A.indicator (fun _ => (1 : ℝ)) x - Aᶜ.indicator (fun _ => (1 : ℝ)) x

noncomputable def splitPrimitive (A : Set ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, signedDensity A t

lemma signedDensity_abs (A : Set ℝ) (x : ℝ) : |signedDensity A x| = 1 := by
  classical
  by_cases hx : x ∈ A <;> simp [signedDensity, hx]

lemma signedDensity_locallyIntegrable {A : Set ℝ} (hA : MeasurableSet A) :
    LocallyIntegrable (signedDensity A) volume := by
  have h1 : LocallyIntegrable (fun _ : ℝ => (1 : ℝ)) volume :=
    continuous_const.locallyIntegrable
  exact (h1.indicator hA).sub (h1.indicator hA.compl)

lemma integral_signedDensity_eq_real_measure_diff {A : Set ℝ} (hA : MeasurableSet A)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, signedDensity A t =
      volume.real (A ∩ Ioc a b) - volume.real (Aᶜ ∩ Ioc a b) := by
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b :=
    intervalIntegrable_const
  change (∫ t in a..b, A.indicator (fun _ => (1 : ℝ)) t -
    Aᶜ.indicator (fun _ => (1 : ℝ)) t) = _
  rw [intervalIntegral.integral_of_le hab, integral_sub (h1.1.indicator hA) (h1.1.indicator hA.compl)]
  change (∫ t, A.indicator (1 : ℝ → ℝ) t ∂(volume.restrict (Ioc a b))) -
    (∫ t, Aᶜ.indicator (1 : ℝ → ℝ) t ∂(volume.restrict (Ioc a b))) = _
  rw [integral_indicator_one hA, integral_indicator_one hA.compl,
    measureReal_restrict_apply hA, measureReal_restrict_apply hA.compl]

lemma strict_splitPrimitive_of_interval_masses {A : Set ℝ} (hA : MeasurableSet A)
    (hmass : ∀ a b : ℝ, a < b → 0 < volume (A ∩ Ioo a b) ∧ 0 < volume (Aᶜ ∩ Ioo a b)) :
    ∀ a b : ℝ, a ≠ b → |splitPrimitive A a - splitPrimitive A b| < dist a b := by
  have hordered (a b : ℝ) (hab : a < b) :
      |splitPrimitive A a - splitPrimitive A b| < dist a b := by
    have hi (x y : ℝ) : IntervalIntegrable (signedDensity A) volume x y := by
      rw [intervalIntegrable_iff]
      exact ((signedDensity_locallyIntegrable hA).integrableOn_isCompact isCompact_uIcc).mono_set
        uIoc_subset_uIcc
    have hd : splitPrimitive A b - splitPrimitive A a = ∫ t in a..b, signedDensity A t := by
      unfold splitPrimitive
      exact intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)
    have hleft : A ∩ Ioc a b ⊆ Ioc a b := inter_subset_right
    have hright : Aᶜ ∩ Ioc a b ⊆ Ioc a b := inter_subset_right
    have hfin : volume (Ioc a b) ≠ ⊤ := measure_Ioc_lt_top.ne
    have hleftFin : volume (A ∩ Ioc a b) ≠ ⊤ := (measure_mono hleft).trans_lt hfin.lt_top |> ne_of_lt
    have hrightFin : volume (Aᶜ ∩ Ioc a b) ≠ ⊤ := (measure_mono hright).trans_lt hfin.lt_top |> ne_of_lt
    have hleftPos : 0 < volume.real (A ∩ Ioc a b) := ENNReal.toReal_pos
      ((hmass a b hab).1.trans_le (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self))).ne'
      hleftFin
    have hrightPos : 0 < volume.real (Aᶜ ∩ Ioc a b) := ENNReal.toReal_pos
      ((hmass a b hab).2.trans_le (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self))).ne'
      hrightFin
    have hsum : volume.real (A ∩ Ioc a b) + volume.real (Aᶜ ∩ Ioc a b) = b - a := by
      have hu : (A ∩ Ioc a b) ∪ (Aᶜ ∩ Ioc a b) = Ioc a b := by
        ext x
        simp
        tauto
      have hdisj : Disjoint (A ∩ Ioc a b) (Aᶜ ∩ Ioc a b) :=
        disjoint_left.mpr (fun _ h₁ h₂ => h₂.1 h₁.1)
      unfold Measure.real
      rw [← ENNReal.toReal_add hleftFin hrightFin, ← measure_union hdisj (hA.compl.inter measurableSet_Ioc),
        hu, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
    rw [abs_sub_comm, hd, integral_signedDensity_eq_real_measure_diff hA hab.le, Real.dist_eq,
      abs_of_neg (sub_neg.mpr hab)]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  intro a b hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hordered a b h
  · rw [abs_sub_comm, dist_comm]
    exact hordered b a h

lemma primitive_hasUnitDeriv_ae {A : Set ℝ} (hA : MeasurableSet A) :
    ∀ᵐ x : ℝ, HasDerivAt (splitPrimitive A) (signedDensity A x) x ∧ |signedDensity A x| = 1 := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (signedDensity_locallyIntegrable hA)] with x hx
  exact ⟨hx 0, signedDensity_abs A x⟩


end OMA.S_mo_473603

end

section

open Set MeasureTheory

namespace OMA.S_mo_473603

def rationalPoints : Set ℝ := Set.range ((↑) : ℚ → ℝ)

lemma compact_positive_avoiding_rationals {U : Set ℝ} (hU : IsOpen U) (hUn : U.Nonempty) :
    ∃ K : Set ℝ, K ⊆ U ∧ K ⊆ rationalPointsᶜ ∧ IsCompact K ∧ 0 < volume K := by
  obtain ⟨x, hx⟩ := hUn
  let B := U ∩ Metric.ball x 1
  have hB : IsOpen B := hU.inter Metric.isOpen_ball
  have hBx : x ∈ B := ⟨hx, Metric.mem_ball_self zero_lt_one⟩
  have hBpos := hB.measure_pos (volume : Measure ℝ) ⟨x, hBx⟩
  have hBfin : (volume : Measure ℝ) B < ⊤ :=
    (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  have hQ : rationalPoints.Countable := Set.countable_range _
  have hM : MeasurableSet (B \ rationalPoints) := hB.measurableSet.diff hQ.measurableSet
  have hmass : (volume : Measure ℝ) (B \ rationalPoints) = volume B :=
    measure_sdiff_null (hQ.measure_zero volume)
  obtain ⟨K, hKs, hK, hKpos⟩ := hM.exists_lt_isCompact_of_ne_top
    (by rw [hmass]; exact hBfin.ne) (by rwa [hmass])
  exact ⟨K, fun z hz => (hKs hz).1.1, fun z hz => (hKs hz).2, hK, hKpos⟩

lemma open_diff_rational_free_nonempty {U C : Set ℝ} (hU : IsOpen U) (hUn : U.Nonempty)
    (hC : IsClosed C) (hQ : C ⊆ rationalPointsᶜ) :
    IsOpen (U \ C) ∧ (U \ C).Nonempty := by
  refine ⟨hU.sdiff hC, ?_⟩
  obtain ⟨x, hx, hxq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).inter_open_nonempty U hU hUn
  exact ⟨x, hx, fun h => hQ h hxq⟩

structure CompactSplit where
  left : Set ℝ
  right : Set ℝ
  leftCompact : IsCompact left
  rightCompact : IsCompact right
  leftAvoidsRationals : left ⊆ rationalPointsᶜ
  rightAvoidsRationals : right ⊆ rationalPointsᶜ
  disjoint : Disjoint left right

def CompactSplit.empty : CompactSplit :=
  ⟨∅, ∅, isCompact_empty, isCompact_empty, empty_subset _, empty_subset _, (by simp)⟩

lemma CompactSplit.exists_extend (P : CompactSplit) {U : Set ℝ}
    (hU : IsOpen U) (hUn : U.Nonempty) :
    ∃ Q : CompactSplit, P.left ⊆ Q.left ∧ P.right ⊆ Q.right ∧
      0 < volume (Q.left ∩ U) ∧ 0 < volume (Q.right ∩ U) := by
  let C := P.left ∪ P.right
  have hc : IsClosed C := (P.leftCompact.union P.rightCompact).isClosed
  have hcr : C ⊆ rationalPointsᶜ := union_subset P.leftAvoidsRationals P.rightAvoidsRationals
  obtain ⟨hO, hOn⟩ := open_diff_rational_free_nonempty hU hUn hc hcr
  obtain ⟨L, hlS, hlQ, hlC, hlP⟩ := compact_positive_avoiding_rationals hO hOn
  obtain ⟨hO', hOn'⟩ := open_diff_rational_free_nonempty hO hOn hlC.isClosed hlQ
  obtain ⟨R, hrS, hrQ, hrC, hrP⟩ := compact_positive_avoiding_rationals hO' hOn'
  have hD : Disjoint (P.left ∪ L) (P.right ∪ R) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact disjoint_left.mp P.disjoint hx hy
    · exact (hrS hy).1.2 (Or.inl hx)
    · exact (hlS hx).2 (Or.inr hy)
    · exact (hrS hy).2 hx
  let Q : CompactSplit := ⟨P.left ∪ L, P.right ∪ R, P.leftCompact.union hlC,
    P.rightCompact.union hrC, union_subset P.leftAvoidsRationals hlQ,
    union_subset P.rightAvoidsRationals hrQ, hD⟩
  exact ⟨Q, subset_union_left, subset_union_left,
    hlP.trans_le (measure_mono fun x hx => ⟨Or.inr hx, (hlS hx).1⟩),
    hrP.trans_le (measure_mono fun x hx => ⟨Or.inr hx, (hrS hx).1.1⟩)⟩

noncomputable def rationalTestInterval (n : ℕ) : Set ℝ :=
  match Encodable.decode (α := ℚ × ℚ) n with
  | some (a, b) => if a < b then Ioo (a : ℝ) (b : ℝ) else Ioo 0 1
  | none => Ioo 0 1

lemma rationalTestInterval_open_nonempty (n : ℕ) :
    IsOpen (rationalTestInterval n) ∧ (rationalTestInterval n).Nonempty := by
  unfold rationalTestInterval
  split
  · rename_i a b _
    by_cases hab : a < b
    · exact if_pos hab ▸ ⟨isOpen_Ioo, nonempty_Ioo.mpr (by exact_mod_cast hab)⟩
    · simpa [hab] using And.intro (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
        (nonempty_Ioo.mpr (show (0 : ℝ) < 1 by norm_num))
  · exact ⟨isOpen_Ioo, nonempty_Ioo.mpr zero_lt_one⟩

lemma exists_rationalTestInterval_subset {a b : ℝ} (hab : a < b) :
    ∃ n : ℕ, rationalTestInterval n ⊆ Ioo a b := by
  obtain ⟨p, hap, hpb⟩ := exists_rat_btwn hab
  obtain ⟨q, hpq, hqb⟩ := exists_rat_btwn hpb
  have hpq' : p < q := by exact_mod_cast hpq
  refine ⟨Encodable.encode (p, q), ?_⟩
  simp only [rationalTestInterval, Encodable.encodek, hpq', if_true]
  exact Ioo_subset_Ioo hap.le hqb.le

noncomputable def splitStage : ℕ → CompactSplit
  | 0 => CompactSplit.empty
  | n + 1 => Classical.choose ((splitStage n).exists_extend
      (rationalTestInterval_open_nonempty n).1 (rationalTestInterval_open_nonempty n).2)

lemma splitStage_succ (n : ℕ) :
    (splitStage n).left ⊆ (splitStage (n + 1)).left ∧
    (splitStage n).right ⊆ (splitStage (n + 1)).right ∧
    0 < volume ((splitStage (n + 1)).left ∩ rationalTestInterval n) ∧
    0 < volume ((splitStage (n + 1)).right ∩ rationalTestInterval n) :=
  Classical.choose_spec ((splitStage n).exists_extend
    (rationalTestInterval_open_nonempty n).1 (rationalTestInterval_open_nonempty n).2)

theorem exists_measurable_interval_split :
    ∃ A : Set ℝ, MeasurableSet A ∧
      ∀ a b : ℝ, a < b → 0 < volume (A ∩ Ioo a b) ∧ 0 < volume (Aᶜ ∩ Ioo a b) := by
  let A := ⋃ n, (splitStage n).left
  have hA : MeasurableSet A := MeasurableSet.iUnion (fun n => (splitStage n).leftCompact.measurableSet)
  have hl : Monotone (fun n => (splitStage n).left) :=
    monotone_nat_of_le_succ (fun n => (splitStage_succ n).1)
  have hr : Monotone (fun n => (splitStage n).right) :=
    monotone_nat_of_le_succ (fun n => (splitStage_succ n).2.1)
  have hright (n : ℕ) : (splitStage n).right ⊆ Aᶜ := by
    intro x hx hxA
    obtain ⟨m, hm⟩ := mem_iUnion.mp hxA
    exact disjoint_left.mp (splitStage (max m n)).disjoint
      (hl (le_max_left m n) hm) (hr (le_max_right m n) hx)
  refine ⟨A, hA, fun a b hab => ?_⟩
  obtain ⟨n, hn⟩ := exists_rationalTestInterval_subset hab
  refine ⟨(splitStage_succ n).2.2.1.trans_le (measure_mono ?_),
    (splitStage_succ n).2.2.2.trans_le (measure_mono ?_)⟩
  · exact inter_subset_inter (subset_iUnion (fun m => (splitStage m).left) (n + 1)) hn
  · exact inter_subset_inter (hright (n + 1)) hn


end OMA.S_mo_473603

end

section

open Filter MeasureTheory Set
open scoped Topology

namespace OMA.S_mo_473603

theorem exists_real_strict_unit_derivative :
    ∃ f g : ℝ → ℝ, ∃ N : Set ℝ, MeasurableSet N ∧ volume N = 0 ∧
      LipschitzWith 1 f ∧ (∀ a b, a ≠ b → |f a - f b| < dist a b) ∧
      ∀ x ∉ N, HasDerivAt f (g x) x ∧ |g x| = 1 := by
  obtain ⟨A, hA, hmass⟩ := exists_measurable_interval_split
  let f := splitPrimitive A
  let g := signedDensity A
  have hstrict : ∀ a b, a ≠ b → |f a - f b| < dist a b :=
    strict_splitPrimitive_of_interval_masses hA hmass
  have hLip : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    by_cases hxy : x = y
    · simp [hxy]
    · simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using (hstrict x y hxy).le
  let bad := {x | ¬ (HasDerivAt f (g x) x ∧ |g x| = 1)}
  let N := toMeasurable volume bad
  have hbad : (volume : Measure ℝ) bad = 0 := ae_iff.mp (primitive_hasUnitDeriv_ae hA)
  refine ⟨f, g, N, measurableSet_toMeasurable _ _, (measure_toMeasurable bad).trans hbad,
    hLip, hstrict, fun x hx => ?_⟩
  by_contra h
  exact hx (subset_toMeasurable _ _ h)

lemma strict_composition_of_lipschitz_real {X : Type*} [MetricSpace X] {f : ℝ → ℝ}
    (hf : ∀ a b, a ≠ b → |f a - f b| < dist a b)
    {r : X → ℝ} (hr : LipschitzWith 1 r) (t : ℝ) :
    ∀ x y, x ≠ y → |f (r x + t) - f (r y + t)| < dist x y := by
  intro x y hxy
  by_cases h : r x + t = r y + t
  · simpa [h] using dist_pos.mpr hxy
  · apply (hf _ _ h).trans_le
    have h₁ := hr.dist_le_mul x y
    simp only [NNReal.coe_one, one_mul] at h₁
    calc
      _ = dist (r x) (r y) := by simp [Real.dist_eq]
      _ ≤ _ := h₁

end OMA.S_mo_473603

end

section

open Filter MeasureTheory Manifold Set

namespace OMA.S_mo_473603

lemma ae_shift_avoids_null_under_chart_volume
    {n : ℕ} {M : Type*} [MetricSpace M] [SecondCountableTopology M] [Nonempty M]
    [ChartedSpace (Model n) M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) (hμ : HasVolumeNullSets (n := n) μ)
    {r : M → ℝ} (hr : Continuous r) {N : Set ℝ} (hN : MeasurableSet N)
    (hn : (volume : Measure ℝ) N = 0) :
    ∀ᵐ t : ℝ, ∀ᵐ x ∂μ, r x + t ∉ N := by
  classical
  let charts (x : M) := chartAt (Model n) x
  have hcover : (univ : Set M) ⊆ ⋃ x : M, (charts x).source :=
    fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source (Model n) x⟩
  obtain ⟨c, hc⟩ := isLindelof_univ.indexed_countable_subcover (fun x => (charts x).source)
    (fun x => (charts x).open_source) hcover
  have hlocal (i : ℕ) : ∀ᵐ t : ℝ, ∀ᵐ x ∂μ.restrict (charts (c i)).source, r x + t ∉ N := by
    let e := charts (c i)
    let ν : Measure (Model n) := volume.restrict e.target
    let r' := e.target.piecewise (r ∘ e.symm) (fun _ => 0)
    have hsource := e.open_source.measurableSet
    have htarget := e.open_target.measurableSet
    have hr' : Measurable r' :=
      (hr.comp_continuousOn e.symm.continuousOn).measurable_piecewise
        continuous_const.continuousOn htarget
    have hν : Measure.map e (μ.restrict e.source) ≪ ν := (hμ (c i)).1
    have he : AEMeasurable e (μ.restrict e.source) := e.continuousOn.aemeasurable hsource
    filter_upwards [ae_shift_avoids_measurable_null ν hr' hN hn] with t ht
    have hm : MeasurableSet {u : Model n | r' u + t ∉ N} :=
      (hN.preimage (hr'.add measurable_const)).compl
    have ht' : ∀ᵐ x ∂μ.restrict e.source, r' (e x) + t ∉ N :=
      (ae_map_iff he hm).mp (hν.ae_le ht)
    filter_upwards [ht', ae_restrict_mem hsource] with x hx hxs
    have hxt : e x ∈ e.target := e.map_source hxs
    have heq : r' (e x) = r x := by
      dsimp only [r']
      rw [piecewise_eq_of_mem _ _ _ hxt, Function.comp_apply, e.left_inv hxs]
    rwa [heq] at hx
  have hAll : ∀ᵐ t : ℝ, ∀ i, ∀ᵐ x ∂μ.restrict (charts (c i)).source, r x + t ∉ N :=
    ae_all_iff.mpr hlocal
  filter_upwards [hAll] with t ht
  have hU : ∀ᵐ x ∂μ, ∀ i, x ∈ (charts (c i)).source → r x + t ∉ N :=
    ae_all_iff.mpr fun i => (ae_restrict_iff' (charts (c i)).open_source.measurableSet).mp (ht i)
  filter_upwards [hU] with x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc (mem_univ x))
  exact hx i hi


end OMA.S_mo_473603

end

section

open Bundle Filter MeasureTheory Manifold
open scoped ContDiff Topology

namespace OMA.S_mo_473603

lemma unit_norm_comp_real_derivative
    {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (Model n) M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    {r : M → ℝ} {f : ℝ → ℝ} {x : M} {t c : ℝ}
    (hr : MDifferentiableAt 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) r x)
    (hrnorm : ‖mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) r x‖ = 1)
    (hf : HasDerivAt f c (r x + t)) (hc : |c| = 1) :
    MDifferentiableAt 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) (fun y => f (r y + t)) x ∧
      ‖mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) (fun y => f (r y + t)) x‖ = 1 := by
  let g (a : ℝ) := f (a + t)
  have hg : HasDerivAt g c (r x) := by
    simpa only [g, Function.comp_def, mul_one] using
      hf.comp (r x) ((hasDerivAt_id' (r x)).add_const t)
  have hgM := hg.hasFDerivAt.hasMFDerivAt
  have hd := hgM.comp x hr.hasMFDerivAt
  refine ⟨hd.mdifferentiableAt, ?_⟩
  change ‖mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) (g ∘ r) x‖ = 1
  rw [hd.mfderiv]
  let L := mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) r x
  let T : TangentSpace 𝓘(ℝ, ℝ) (r x) →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (g (r x)) :=
    (1 : ℝ →L[ℝ] ℝ).smulRight c
  change ‖T.comp L‖ = 1
  have hp (v : TangentSpace 𝓘(ℝ, Model n) x) : ‖(T.comp L) v‖ = ‖L v‖ := by
    rw [ContinuousLinearMap.comp_apply]
    rw [norm_tangentSpace_vectorSpace, norm_tangentSpace_vectorSpace]
    let u : ℝ := L v
    change ‖u * c‖ = ‖u‖
    simp [Real.norm_eq_abs, hc]
  have hn : ‖T.comp L‖ = ‖L‖ := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ L.opNorm_nonneg fun v => (hp v).le.trans (L.le_opNorm v))
    (ContinuousLinearMap.opNorm_le_bound _ (T.comp L).opNorm_nonneg fun v =>
      (hp v).symm.le.trans ((T.comp L).le_opNorm v))
  exact hn.trans hrnorm

theorem exists_strict_manifold_contraction_of_unit_radial_differential
    {n : ℕ} {M : Type*} [MetricSpace M] [SecondCountableTopology M] [Nonempty M]
    [ChartedSpace (Model n) M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    (hμ : HasVolumeNullSets (n := n) μ)
    {r : M → ℝ} (hr : LipschitzWith 1 r)
    (hRad : ∀ᵐ x ∂μ, MDifferentiableAt 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) r x ∧
        ‖mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) r x‖ = 1) :
    ∃ F : M → ℝ, LipschitzWith 1 F ∧
      (∀ x y, x ≠ y → |F x - F y| < dist x y) ∧
      ∀ᵐ x ∂μ, MDifferentiableAt 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) F x ∧
        ‖mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) F x‖ = 1 := by
  obtain ⟨f, g, N, hN, hn, hf, hfs, hderiv⟩ := exists_real_strict_unit_derivative
  obtain ⟨t, ht⟩ := (ae_shift_avoids_null_under_chart_volume μ hμ hr.continuous hN hn).exists
  have htLip : LipschitzWith 1 (fun x => r x + t) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa [Real.dist_eq] using hr.dist_le_mul x y
  refine ⟨fun x => f (r x + t), ?_, strict_composition_of_lipschitz_real hfs hr t, ?_⟩
  · simpa only [Function.comp_def, mul_one] using hf.comp htLip
  · filter_upwards [ht, hRad] with x hx hxr
    exact unit_norm_comp_real_derivative hxr.1 hxr.2
      (hderiv (r x + t) hx).1 (hderiv (r x + t) hx).2


end OMA.S_mo_473603

end

section

open Bundle Filter MeasureTheory Manifold Set
open scoped ContDiff Topology

namespace OMA.S_mo_473603

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (Model n) M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
  [hR : IsRiemannianManifold 𝓘(ℝ, Model n) M]

include hR in
lemma exists_near_radial_descent (o x : M) {r ε : ℝ}
    (hr : 0 < r) (hro : r < dist x o) (hε : 0 < ε) :
    ∃ y : M, dist x y = r ∧ dist y o < dist x o - r + ε := by
  let I := 𝓘(ℝ, Model n)
  have hpath :
      riemannianEDist I x o < ENNReal.ofReal (dist x o + ε) := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hε)
  obtain ⟨γ, hzero, hone, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hpath
  let f (t : ℝ) := dist x (γ t)
  have hcont : Continuous (fun z : M => dist x z) := continuous_const.dist continuous_id
  have hf : ContinuousOn f (Icc 0 1) := hcont.comp_continuousOn hγ.continuousOn
  have hf0 : f 0 = 0 := by simp [f, hzero]
  have hf1 : f 1 = dist x o := by simp [f, hone]
  have hmem : r ∈ Icc (f 0) (f 1) := by rw [hf0, hf1]; exact ⟨hr.le, hro.le⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf hmem
  have h₁ : edist x (γ t) ≤ pathELength I γ 0 t := by
    rw [IsRiemannianManifold.out (I := I)]
    exact riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc_right ht.2)) hzero rfl ht.1
  have h₂ : edist (γ t) o ≤ pathELength I γ t 1 := by
    rw [IsRiemannianManifold.out (I := I)]
    exact riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc_left ht.1)) rfl hone ht.2
  have hlen' : pathELength I γ 0 t + pathELength I γ t 1 <
      ENNReal.ofReal (dist x o + ε) := by
    rw [pathELength_add ht.1 ht.2]
    exact hlen
  have hadd := (add_le_add h₁ h₂).trans_lt hlen'
  simp only [edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at hadd
  have hsum : dist x (γ t) + dist (γ t) o < dist x o + ε :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hadd
  exact ⟨γ t, hft, by linarith⟩

include hR in
lemma no_anchored_slope_lt_one (o x : M) (hxo : x ≠ o) {c : ℝ} (hc : c < 1) :
    ¬ ∀ᶠ y in 𝓝 x, dist x o - dist y o ≤ c * dist x y := by
  intro h
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp h
  let r := min ρ (dist x o) / 2
  have hdist : 0 < dist x o := dist_pos.mpr hxo
  have hr : 0 < r := by dsimp [r]; positivity
  have hrρ : r < ρ := (half_lt_self (lt_min hρ hdist)).trans_le (min_le_left _ _)
  have hro : r < dist x o := (half_lt_self (lt_min hρ hdist)).trans_le (min_le_right _ _)
  have hε : 0 < (1 - c) * r / 2 := by positivity
  obtain ⟨y, hy, hdecline⟩ := exists_near_radial_descent (n := n) o x hr hro hε
  have hyb : y ∈ Metric.ball x ρ := by rw [Metric.mem_ball, dist_comm, hy]; exact hrρ
  have hb := hball y hyb
  rw [hy] at hb
  linarith


end OMA.S_mo_473603

end

section

open Bundle Filter MeasureTheory Manifold Set Metric
open scoped ContDiff NNReal Topology

namespace OMA.S_mo_473603

noncomputable local instance inverseChartTangentNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) :=
  normedAddCommGroupTangentSpaceVectorSpace x

noncomputable local instance inverseChartTangentNormedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) :=
  normedSpaceTangentSpaceVectorSpace x

lemma inverse_chart_lipschitz_on_ball
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [MetricSpace M]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] (x : M) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0,
      (ball (extChartAt I x x) r ∩ range I) ⊆ (extChartAt I x).target ∧
      LipschitzOnWith C (extChartAt I x).symm (ball (extChartAt I x x) r ∩ range I) := by
  let e := extChartAt I x
  obtain ⟨C, -, hC⟩ := eventually_enorm_mfderivWithin_symm_extChartAt_lt I x
  have ht := extChartAt_target_mem_nhdsWithin (I := I) x
  have hball := inter_mem ht hC
  obtain ⟨r, hr, hrsub⟩ := mem_nhdsWithin_iff.mp hball
  refine ⟨r, hr, C, hrsub.trans inter_subset_left, ?_⟩
  intro u hu v hv
  let η := ContinuousAffineMap.lineMap (R := ℝ) u v
  let γ := e.symm ∘ η
  have hηB : Icc 0 1 ⊆ (⇑η) ⁻¹' (ball (e x) r ∩ range I) := by
    simp only [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap, η]
    exact ((convex_ball _ _).inter I.convex_range).segment_subset hu hv
  have hη := hηB.trans (preimage_mono hrsub)
  simp only [preimage_inter, subset_inter_iff] at hη
  have hs : CMDiff[Icc 0 1] 1 η := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have hγ : CMDiff[Icc 0 1] 1 γ := (contMDiffOn_extChartAt_symm x).comp hs hη.1
  have hpath : edist (e.symm u) (e.symm v) ≤ pathELength I γ 0 1 := by
    rw [IsRiemannianManifold.out (I := I)]
    exact riemannianEDist_le_pathELength hγ
      (by simp [γ, η, ContinuousAffineMap.coe_lineMap_eq])
      (by simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]) zero_le_one
  apply hpath.trans
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hd : mfderiv[Icc 0 1] γ t =
      (mfderiv[range I] e.symm (η t)) ∘L (mfderiv[Icc 0 1] η t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hη.1 ht)
    · exact hs.mdifferentiableOn one_ne_zero t ht
    · exact hη.1.trans (preimage_mono (extChartAt_target_subset_range x))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have hda : mfderiv[Icc 0 1] γ t 1 =
      (mfderiv[range I] e.symm (η t)) (mfderiv[Icc 0 1] η t 1) := congr($hd 1)
  rw [hda]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  · exact (hη.2 ht).le
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_of_eq rfl


end OMA.S_mo_473603

end

section

open Bundle Filter MeasureTheory Manifold Set Metric
open scoped ContDiff NNReal Topology

namespace OMA.S_mo_473603

lemma ae_mdifferentiable_real_of_lipschitz
    {n : ℕ} {M : Type*} [MetricSpace M] [SecondCountableTopology M] [Nonempty M]
    [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    [IsContinuousRiemannianBundle (Model n) (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Model n) M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) (hμ : HasVolumeNullSets (n := n) μ)
    {f : M → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) :
    ∀ᵐ x ∂μ, MDifferentiableAt 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f x := by
  classical
  let I := 𝓘(ℝ, Model n)
  let e (x : M) := extChartAt I x
  let c (x : M) := chartAt (Model n) x
  have hrange : range I = univ := by simp [I]
  have he (x y : M) : e x y = c x y := rfl
  have hlocal (x : M) :
      ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ≥0, LipschitzOnWith K (e x).symm (ball (c x x) r) := by
    obtain ⟨r, hr, K, _, hK⟩ := inverse_chart_lipschitz_on_ball I x
    refine ⟨r, hr, K, ?_⟩
    simpa only [hrange, inter_univ, ← he x x] using hK
  choose radius radiusPos K hK using hlocal
  let B (x : M) := ball (c x x) (radius x)
  let U (x : M) := (c x).source ∩ (c x) ⁻¹' B x
  have hopen (x : M) : IsOpen (U x) := (c x).isOpen_inter_preimage isOpen_ball
  have hself (x : M) : x ∈ U x :=
    ⟨mem_chart_source (Model n) x, mem_ball_self (radiusPos x)⟩
  obtain ⟨a, ha⟩ := isLindelof_univ.indexed_countable_subcover U hopen
    (fun x _ => mem_iUnion.mpr ⟨x, hself x⟩)
  have haelocal (x : M) :
      ∀ᵐ y ∂μ, y ∈ U x → MDifferentiableAt I 𝓘(ℝ, ℝ) f y := by
    let g : Model n → ℝ := f ∘ (e x).symm
    have hLip : LipschitzOnWith (C * K x) g (B x) := hf.comp_lipschitzOnWith (hK x)
    have hd : ∀ᵐ u ∂(volume : Measure (Model n)), u ∈ B x → DifferentiableAt ℝ g u := by
      filter_upwards [hLip.ae_differentiableWithinAt_of_mem] with u hu huB
      exact (hu huB).differentiableAt (isOpen_ball.mem_nhds huB)
    let bad := {u | ¬ (u ∈ B x → DifferentiableAt ℝ g u)}
    let N := toMeasurable (volume : Measure (Model n)) bad
    have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
    have hN : volume N = 0 := (measure_toMeasurable bad).trans (ae_iff.mp hd)
    have hN' : (volume.restrict (c x).target) N = 0 := by
      rw [Measure.restrict_apply hNm]
      exact measure_mono_null inter_subset_left hN
    have hN'' := (hμ x).1 hN'
    have hAeMap : ∀ᵐ u ∂((Measure.map (c x) (μ.restrict (c x).source))), u ∉ N :=
      ae_iff.mpr (by simpa using hN'')
    have hcm : AEMeasurable (c x) (μ.restrict (c x).source) :=
      (c x).continuousOn.aemeasurable (c x).open_source.measurableSet
    have hpre := (ae_map_iff hcm hNm.compl).mp hAeMap
    have hpre' := (ae_restrict_iff' (c x).open_source.measurableSet).mp hpre
    filter_upwards [hpre'] with y hy hyU
    have hyN := hy hyU.1
    have hgood : (c x) y ∈ B x → DifferentiableAt ℝ g ((c x) y) := by
      by_contra h
      exact hyN (subset_toMeasurable _ _ h)
    have hdy := hgood hyU.2
    apply (mdifferentiableAt_iff_source_of_mem_source (I := I) (I' := 𝓘(ℝ, ℝ)) hyU.1).mpr
    rw [hrange, mdifferentiableWithinAt_univ, mdifferentiableAt_iff_differentiableAt]
    exact hdy
  have hall := ae_all_iff.mpr (fun i : ℕ => haelocal (a i))
  filter_upwards [hall] with y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ha (mem_univ y))
  exact hy i hi


end OMA.S_mo_473603

end

section

open Bundle Filter MeasureTheory Manifold Set
open scoped ContDiff Topology

namespace OMA.S_mo_473603

lemma chart_volume_singleton_null
    {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (Model n) M]
    [MeasurableSpace M] [BorelSpace M] (hn : 0 < n) (μ : Measure M)
    (hμ : HasVolumeNullSets (n := n) μ) (x : M) : μ {x} = 0 := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e := chartAt (Model n) x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hq : (volume : Measure (Model n)) {e x} = 0 := measure_singleton _
  have hq' : (volume.restrict e.target) {e x} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left hq
  have hm : (Measure.map e (μ.restrict e.source)) {e x} = 0 := (hμ x).1 hq'
  have he : AEMeasurable e (μ.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  rw [Measure.map_apply_of_aemeasurable he (measurableSet_singleton _)] at hm
  have hs : (μ.restrict e.source) {x} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr (mem_preimage.mpr (mem_singleton _))) hm
  rwa [Measure.restrict_apply (measurableSet_singleton _), inter_eq_left.mpr (singleton_subset_iff.mpr hx)] at hs

lemma radial_distance_mdifferentiable_off_center_ae
    {n : ℕ} {M : Type*} [MetricSpace M] [SecondCountableTopology M] [Nonempty M]
    [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    [IsContinuousRiemannianBundle (Model n) (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Model n) M] [MeasurableSpace M] [BorelSpace M]
    (hn : 0 < n) (μ : Measure M) (hμ : HasVolumeNullSets (n := n) μ) (o : M) :
    ∀ᵐ x ∂μ, x ≠ o ∧ MDifferentiableAt 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) (fun y => dist y o) x := by
  have hL : LipschitzWith 1 (fun y => dist y o) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_dist_sub_le x y o
  have hNe : ∀ᵐ x ∂μ, x ≠ o := ae_iff.mpr (by simpa using chart_volume_singleton_null hn μ hμ o)
  exact hNe.and (ae_mdifferentiable_real_of_lipschitz μ hμ hL)


end OMA.S_mo_473603

end

section

open Bundle Filter Manifold Set
open scoped ContDiff Topology

namespace OMA.S_mo_473603

section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]

noncomputable def frameToModel (x y : M) : TangentSpace I y →L[ℝ] E :=
  (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y

noncomputable def frameFromModel (x y : M) : E →L[ℝ] TangentSpace I y :=
  (trivializationAt E (TangentSpace I) x).symmL ℝ y

lemma frame_inverse (x : M) (u : E) :
    frameToModel I x x (frameFromModel I x x u) = u := by
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  let L := (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x hx
  have h := L.apply_symm_apply u
  simp only [frameToModel, frameFromModel, Trivialization.continuousLinearMapAt_apply,
    Trivialization.symmL_apply _ hx]
  simpa [L, Trivialization.coe_continuousLinearEquivAt_eq _ hx] using h

lemma frame_inverse' (x : M) (v : TangentSpace I x) :
    frameFromModel I x x (frameToModel I x x v) = v := by
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  let L := (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x hx
  have h := L.symm_apply_apply v
  simp only [frameToModel, frameFromModel, Trivialization.continuousLinearMapAt_apply,
    Trivialization.symmL_apply _ hx]
  simpa [L, Trivialization.coe_continuousLinearEquivAt_eq _ hx] using h

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

lemma eventually_frame_change_bounds (x : M) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ y in 𝓝 x,
      (∀ v : TangentSpace I y, ‖frameFromModel I x x (frameToModel I x y v)‖ ≤ r * ‖v‖) ∧
      (∀ u : E, ‖frameFromModel I x y u‖ ≤ r * ‖frameFromModel I x x u‖) := by
  filter_upwards [eventually_norm_symmL_trivializationAt_self_comp_lt E (TangentSpace I) x hr,
    eventually_norm_symmL_trivializationAt_comp_self_lt E (TangentSpace I) x hr] with y h₁ h₂
  change ‖(frameFromModel I x x).comp (frameToModel I x y)‖ < r at h₁
  change ‖(frameFromModel I x y).comp (frameToModel I x x)‖ < r at h₂
  refine ⟨fun v => ?_, fun u => ?_⟩
  · exact ((ContinuousLinearMap.le_opNorm
      ((frameFromModel I x x).comp (frameToModel I x y)) v)).trans
      (mul_le_mul_of_nonneg_right h₁.le (norm_nonneg _))
  · have h := (ContinuousLinearMap.le_opNorm
      ((frameFromModel I x y).comp (frameToModel I x x)) (frameFromModel I x x u)).trans
      (mul_le_mul_of_nonneg_right h₂.le (norm_nonneg _))
    simpa only [ContinuousLinearMap.comp_apply, frame_inverse I x] using h

end


end OMA.S_mo_473603

end

section

open Bundle Filter Manifold MeasureTheory Set Metric
open scoped ContDiff NNReal Topology ENNReal

namespace OMA.S_mo_473603

noncomputable local instance chartChordTangentNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) :=
  normedAddCommGroupTangentSpaceVectorSpace x

noncomputable local instance chartChordTangentNormedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) :=
  normedSpaceTangentSpaceVectorSpace x

lemma frozen_chord_le_path_length
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [MetricSpace M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (x : M) (C : ℝ≥0) (γ : ℝ → M) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1))
    (hs : MapsTo γ (Icc 0 1) (chartAt H x).source)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : TangentSpace I (γ t),
      ‖frameFromModel I x x (frameToModel I x (γ t) v)‖ ≤ (C : ℝ) * ‖v‖) :
    ‖frameFromModel I x x (extChartAt I x (γ 1) - extChartAt I x (γ 0))‖ₑ ≤
      C * pathELength I γ 0 1 := by
  let γ' := extChartAt I x ∘ γ
  let S := frameFromModel I x x
  let δ := S ∘ γ'
  have hγ'M : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ' (Icc 0 1) :=
    contMDiffOn_extChartAt.comp hγ hs
  have hγ' : ContDiffOn ℝ 1 γ' (Icc 0 1) := contMDiffOn_iff_contDiffOn.mp hγ'M
  have hδ : ContDiffOn ℝ 1 δ (Icc 0 1) := S.contDiff.comp_contDiffOn hγ'
  have hEq : S (γ' 1 - γ' 0) = δ 1 - δ 0 := map_sub S _ _
  change ‖S (γ' 1 - γ' 0)‖ₑ ≤ _
  rw [hEq]
  calc
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin δ (Icc 0 1) t‖ₑ :=
      enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hδ zero_le_one
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, C * ‖mfderiv[Icc 0 1] γ t 1‖ₑ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      have hu := uniqueDiffOn_Icc zero_lt_one t ht
      have hγ'd := hγ'.differentiableOn one_ne_zero t ht
      have hder : derivWithin δ (Icc 0 1) t = S (derivWithin γ' (Icc 0 1) t) := by
        have hd := ((S.hasFDerivAt).comp_hasFDerivWithinAt t hγ'd.hasFDerivWithinAt).fderivWithin hu
        have he := congr($hd 1)
        simpa only [fderivWithin_derivWithin, ContinuousLinearMap.comp_apply] using he
      have hcγ : mfderiv[Icc 0 1] γ' t =
          (mfderiv% (extChartAt I x) (γ t)) ∘L (mfderiv[Icc 0 1] γ t) := by
        apply mfderiv_comp_mfderivWithin
        · exact mdifferentiableAt_extChartAt (hs ht)
        · exact hγ.mdifferentiableOn one_ne_zero t ht
        · exact uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hu
      have hde : derivWithin γ' (Icc 0 1) t =
          frameToModel I x (γ t) (mfderiv[Icc 0 1] γ t 1) := by
        rw [← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin, hcγ]
        rw [frameToModel, TangentBundle.continuousLinearMapAt_trivializationAt (hs ht)]
        rfl
      rw [hder, hde]
      simpa only [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm]
        using ENNReal.ofReal_le_ofReal (hC t ht (mfderiv[Icc 0 1] γ t 1))
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, pathELength_eq_lintegral_mfderivWithin_Icc]


end OMA.S_mo_473603

end

section

open Bundle Filter Manifold MeasureTheory Set Metric
open scoped ContDiff NNReal Topology ENNReal

namespace OMA.S_mo_473603

lemma eventually_frozen_chord_le_edist
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [MetricSpace M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] (x : M) (C : ℝ≥0) (hC : 1 < (C : ℝ)) :
    ∀ᶠ y in 𝓝 x,
      ‖frameFromModel I x x (extChartAt I x y - extChartAt I x x)‖ₑ ≤ C * edist x y := by
  obtain ⟨D, hD, hDC⟩ := exists_between hC
  lift D to ℝ≥0 using by linarith
  have hD0 : 0 < (D : ℝ) := by linarith
  let W : Set M := (chartAt H x).source ∩ {y | ∀ v : TangentSpace I y,
    ‖frameFromModel I x x (frameToModel I x y v)‖ ≤ (D : ℝ) * ‖v‖}
  have hW : W ∈ 𝓝 x := inter_mem (chart_source_mem_nhds H x)
    ((eventually_frame_change_bounds I x hD).mono fun _ h => h.1)
  obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.mp hW
  filter_upwards [ball_mem_nhds x (half_pos hρ)] with y hy
  by_cases hxy : x = y
  · subst y
    simp
  have hdist : 0 < dist x y := dist_pos.mpr hxy
  have hyd : dist x y < ρ / 2 := by simpa only [mem_ball, dist_comm y x] using hy
  let ε := min (ρ / 2) (((C : ℝ) - (D : ℝ)) * dist x y / (D : ℝ))
  have hε : 0 < ε := lt_min (half_pos hρ) (div_pos (mul_pos (sub_pos.mpr hDC) hdist) hD0)
  have hερ : dist x y + ε < ρ := by
    have he : ε ≤ ρ / 2 := min_le_left _ _
    linarith
  have hεC : (D : ℝ) * (dist x y + ε) ≤ (C : ℝ) * dist x y := by
    have he : ε ≤ ((C : ℝ) - (D : ℝ)) * dist x y / (D : ℝ) := min_le_right _ _
    have he' := (le_div_iff₀ hD0).mp he
    nlinarith only [he']
  have hshort : riemannianEDist I x y < ENNReal.ofReal (dist x y + ε) := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hε)
  obtain ⟨γ, hx, hy', hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hshort
  have hγW : MapsTo γ (Icc 0 1) W := by
    intro t ht
    apply hρW
    rw [mem_ball, dist_comm (γ t) x]
    have h := (riemannianEDist_le_pathELength (I := I)
      (hγ.mono (Icc_subset_Icc_right ht.2)) hx rfl ht.1).trans
      (pathELength_mono le_rfl ht.2)
    have h' := (h.trans_lt hlen).trans (ENNReal.ofReal_lt_ofReal_iff hρ |>.mpr hερ)
    rw [← IsRiemannianManifold.out (I := I), edist_dist] at h'
    exact (ENNReal.ofReal_lt_ofReal_iff hρ).mp h'
  have hchord := frozen_chord_le_path_length I x D γ hγ
    (fun t ht => (hγW ht).1) (fun t ht => (hγW ht).2)
  rw [hx, hy'] at hchord
  calc
    _ ≤ D * pathELength I γ 0 1 := hchord
    _ ≤ D * ENNReal.ofReal (dist x y + ε) := by gcongr
    _ = ENNReal.ofReal ((D : ℝ) * (dist x y + ε)) := by
      rw [ENNReal.ofReal_mul D.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ ≤ ENNReal.ofReal ((C : ℝ) * dist x y) := ENNReal.ofReal_le_ofReal hεC
    _ = _ := by rw [edist_dist, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]


end OMA.S_mo_473603

end

section

open Bundle Filter Manifold MeasureTheory Set Metric
open scoped ContDiff NNReal Topology ENNReal

namespace OMA.S_mo_473603

noncomputable local instance upperChartTangentNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) :=
  normedAddCommGroupTangentSpaceVectorSpace x

noncomputable local instance upperChartTangentNormedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) :=
  normedSpaceTangentSpaceVectorSpace x

lemma eventually_edist_le_frozen_chord
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [MetricSpace M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] (x : M) (C : ℝ≥0) (hC : 1 < (C : ℝ)) :
    ∀ᶠ y in 𝓝 x,
      edist x y ≤ C * ‖frameFromModel I x x (extChartAt I x y - extChartAt I x x)‖ₑ := by
  let e := extChartAt I x
  let S := frameFromModel I x x
  let W : Set M := {y | ∀ v : E, ‖frameFromModel I x y v‖ ≤ (C : ℝ) * ‖S v‖}
  have hW : W ∈ 𝓝 x := (eventually_frame_change_bounds I x hC).mono fun _ h => h.2
  have hpre : e.symm ⁻¹' W ∈ 𝓝 (e x) := by
    apply (continuousAt_extChartAt_symm (I := I) x).preimage_mem_nhds
    simpa only [e, extChartAt_to_inv] using hW
  have hgood := inter_mem (extChartAt_target_mem_nhdsWithin (I := I) x)
    (nhdsWithin_le_nhds hpre)
  obtain ⟨ρ, hρ, hball⟩ := mem_nhdsWithin_iff.mp hgood
  have hb : e ⁻¹' (ball (e x) ρ ∩ range I) ∈ 𝓝 x := by
    apply extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (by simp)
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (ball_mem_nhds _ hρ)
  filter_upwards [hb, chart_source_mem_nhds H x] with y hy hys
  let η := ContinuousAffineMap.lineMap (R := ℝ) (e x) (e y)
  let γ := e.symm ∘ η
  have hηB : Icc 0 1 ⊆ (⇑η) ⁻¹' (ball (e x) ρ ∩ range I) := by
    simp only [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap, η]
    exact ((convex_ball _ _).inter I.convex_range).segment_subset (by simp [e, hρ]) hy
  have hη := hηB.trans (preimage_mono hball)
  simp only [preimage_inter, subset_inter_iff] at hη
  have hs : CMDiff[Icc 0 1] 1 η := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have hγ : CMDiff[Icc 0 1] 1 γ := (contMDiffOn_extChartAt_symm x).comp hs hη.1
  have hlen : edist x y ≤ pathELength I γ 0 1 := by
    rw [IsRiemannianManifold.out (I := I)]
    exact riemannianEDist_le_pathELength hγ
      (by simp [γ, η, e, ContinuousAffineMap.coe_lineMap_eq])
      (by simp [γ, η, e, ContinuousAffineMap.coe_lineMap_eq, hys]) zero_le_one
  apply hlen.trans
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  have hconst : C * ‖S (e y - e x)‖ₑ =
      ∫⁻ _ in Icc (0 : ℝ) 1, C * ‖S (e y - e x)‖ₑ := by simp
  change _ ≤ C * ‖S (e y - e x)‖ₑ
  rw [hconst]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hd : mfderiv[Icc 0 1] γ t =
      (mfderiv[range I] e.symm (η t)) ∘L (mfderiv[Icc 0 1] η t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hη.1 ht)
    · exact hs.mdifferentiableOn one_ne_zero t ht
    · exact hη.1.trans (preimage_mono (extChartAt_target_subset_range x))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have hder : mfderiv[Icc 0 1] η t 1 = e y - e x := by
    rw [mfderivWithin_eq_fderivWithin]
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one t ht)
      (ContinuousAffineMap.differentiableAt _)]
    rw [η.fderiv]
    calc
      η.contLinear 1 = η.contLinear ((1 : ℝ) -ᵥ (0 : ℝ)) := by simp
      _ = η 1 -ᵥ η 0 := η.contLinear_map_vsub _ _
      _ = e y - e x := by simp [η, ContinuousAffineMap.coe_lineMap_eq]
  have heqt : e (e.symm (η t)) = η t := e.right_inv (hη.1 ht)
  have hst : e.symm (η t) ∈ (chartAt H x).source := by
    rw [← extChartAt_source I x]
    exact e.map_target (hη.1 ht)
  have hframe : frameFromModel I x (e.symm (η t)) =
      mfderiv[range I] e.symm (η t) := by
    unfold frameFromModel
    rw [TangentBundle.symmL_trivializationAt hst]
    rw [show extChartAt I x (e.symm (η t)) = η t from heqt]
  have happly := congr($hd 1)
  rw [ContinuousLinearMap.comp_apply, hder, ← hframe] at happly
  rw [happly, ← (show ENNReal.ofReal (C : ℝ) = (C : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal),
    ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal ((hη.2 ht : e.symm (η t) ∈ W) (e y - e x))


end OMA.S_mo_473603

end

section

open Bundle Filter Manifold Set
open scoped ContDiff Topology

namespace OMA.S_mo_473603

lemma hasFDerivAt_in_frozen_coordinates
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    {x : M} {f : M → ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) :
    HasFDerivAt
      (fun w : TangentSpace 𝓘(ℝ, E) x =>
        f ((extChartAt 𝓘(ℝ, E) x).symm (frameToModel 𝓘(ℝ, E) x x w)))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)
      (frameFromModel 𝓘(ℝ, E) x x (extChartAt 𝓘(ℝ, E) x x)) := by
  let I := 𝓘(ℝ, E)
  let e := extChartAt I x
  let S := frameFromModel I x x
  let P := frameToModel I x x
  let L := mfderiv I 𝓘(ℝ, ℝ) f x
  have hbase : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  have hrange : range I = univ := by simp [I]
  have hmd : MDifferentiableWithinAt I I e.symm (range I) (e x) :=
    mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target x)
  rw [hrange, mdifferentiableWithinAt_univ] at hmd
  have hS : S = mfderiv I I e.symm (e x) := by
    unfold S frameFromModel
    rw [TangentBundle.symmL_trivializationAt (mem_chart_source E x)]
    rw [show range 𝓘(ℝ, E) = univ from hrange, mfderivWithin_univ]
  have hS' : HasMFDerivAt I I e.symm (e x) S := hS ▸ hmd.hasMFDerivAt
  have hL : HasMFDerivAt I 𝓘(ℝ, ℝ) f (e.symm (e x)) L := by
    have hforall : ∀ y : M, y = x → HasMFDerivAt I 𝓘(ℝ, ℝ) f y L := by
      rintro _ rfl
      exact hf.hasMFDerivAt
    exact hforall _ hbase
  have hgM : HasMFDerivAt I 𝓘(ℝ, ℝ) (f ∘ e.symm) (e x) (L.comp S) :=
    hL.comp (e x) hS'
  have hg : HasFDerivAt (f ∘ e.symm) (L.comp S) (e x) := hgM.hasFDerivAt
  have hx' : P (S (e x)) = e x := frame_inverse I x _
  have hg' := (show HasFDerivAt (f ∘ e.symm) (L.comp S) (P (S (e x))) by rwa [hx']).comp
    (S (e x)) P.hasFDerivAt
  have hcomp : (L.comp S).comp P = L := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, S, P, frame_inverse' I x]
  have hg'' : HasFDerivAt ((f ∘ e.symm) ∘ P) ((L.comp S).comp P) (S (e x)) := hg'
  exact hg''.congr_fderiv hcomp


end OMA.S_mo_473603

end

section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff NNReal Topology ENNReal

namespace OMA.S_mo_473603

lemma norm_mfderiv_real_eq_one_of_anchored_slope
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M]
    {x : M} {f : M → ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)
    (hLip : LipschitzWith 1 f)
    (hSlope : ∀ c : ℝ, c < 1 → ¬ ∀ᶠ y in 𝓝 x, f x - f y ≤ c * dist x y) :
    ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x‖ = 1 := by
  let I := 𝓘(ℝ, E)
  let e := extChartAt I x
  let S := frameFromModel I x x
  let P := frameToModel I x x
  let φ (y : M) := S (e y)
  let ψ (w : TangentSpace I x) := e.symm (P w)
  let g (w : TangentSpace I x) : TangentSpace 𝓘(ℝ, ℝ) (f x) := f (ψ w)
  let L := mfderiv I 𝓘(ℝ, ℝ) f x
  let w₀ := φ x
  have hg : HasFDerivAt g L w₀ := hasFDerivAt_in_frozen_coordinates hf
  have hP0 : P w₀ = e x := frame_inverse I x _
  have hψ0 : ψ w₀ = x := by
    dsimp only [ψ]
    rw [hP0]
    exact e.left_inv (mem_extChartAt_source x)
  have hnorm_sub (w : TangentSpace I x) : ‖g w - g w₀‖ = |f (ψ w) - f x| := by
    rw [norm_tangentSpace_vectorSpace]
    change ‖f (ψ w) - f (ψ w₀)‖ = _
    rw [hψ0, Real.norm_eq_abs]
  have hψ : ContinuousAt ψ w₀ := by
    have h : ContinuousAt e.symm (P w₀) := by
      rw [hP0]
      exact continuousAt_extChartAt_symm (I := I) x
    exact h.comp P.continuous.continuousAt
  have hφ : ContinuousAt φ x :=
    S.continuous.continuousAt.comp (continuousAt_extChartAt (I := I) x)
  have hφ' (y : M) (hy : y ∈ e.source) : ψ (φ y) = y := by
    dsimp only [ψ, φ, P, S]
    rw [frame_inverse I x]
    exact e.left_inv hy
  have hT : e.target ∈ 𝓝 (P w₀) := by
    rw [hP0]
    have hrange : range I = univ := by simp [I]
    simpa only [hrange, nhdsWithin_univ] using extChartAt_target_mem_nhdsWithin (I := I) x
  change ‖L‖ = 1
  apply le_antisymm
  · by_contra! h
    obtain ⟨C, hC, hLC⟩ := exists_between h
    lift C to ℝ≥0 using by linarith
    have hupper := eventually_edist_le_frozen_chord I x C hC
    have hpre : ∀ᶠ w in 𝓝 w₀, edist x (ψ w) ≤ C * ‖φ (ψ w) - φ x‖ₑ := by
      have he := hψ.eventually (show ∀ᶠ y in 𝓝 (ψ w₀),
          edist x y ≤ C * ‖S (e y - e x)‖ₑ by rwa [hψ0])
      simpa only [φ, ← map_sub] using he
    have hTarget : ∀ᶠ w in 𝓝 w₀, P w ∈ e.target :=
      P.continuous.continuousAt.preimage_mem_nhds hT
    have hLip' : ∀ᶠ w in 𝓝 w₀, ‖g w - g w₀‖ ≤ (C : ℝ) * ‖w - w₀‖ := by
      filter_upwards [hpre, hTarget] with w hw hwT
      have hφw : φ (ψ w) = w := by
        dsimp only [φ, ψ]
        rw [e.right_inv hwT]
        exact frame_inverse' I x w
      rw [hφw, edist_dist, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul C.coe_nonneg] at hw
      have hw' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hw
      have hgLip : ‖g w - g w₀‖ ≤ dist x (ψ w) := by
        rw [hnorm_sub, ← Real.dist_eq]
        exact (by simpa only [NNReal.coe_one, one_mul, dist_comm (ψ w) x] using
          hLip.dist_le_mul (ψ w) x)
      exact hgLip.trans hw'
    have hnorm := norm_fderiv_le_of_lip' ℝ C.coe_nonneg hLip'
    rw [hg.fderiv] at hnorm
    exact hLC.not_ge hnorm
  · by_contra! h
    obtain ⟨d, hLd, hd1⟩ := exists_between h
    have hd0 : 0 < d := (norm_nonneg L).trans_lt hLd
    obtain ⟨C, hC, hCd⟩ := exists_between ((one_lt_inv₀ hd0).mpr hd1)
    lift C to ℝ≥0 using by linarith
    have hCd1 : d * (C : ℝ) < 1 := calc
      _ < d * d⁻¹ := mul_lt_mul_of_pos_left hCd hd0
      _ = _ := mul_inv_cancel₀ hd0.ne'
    have herr := hg.isLittleO.bound (sub_pos.mpr hLd)
    have hLip' : ∀ᶠ w in 𝓝 w₀, ‖g w - g w₀‖ ≤ d * ‖w - w₀‖ := by
      filter_upwards [herr] with w hw
      calc
        ‖g w - g w₀‖ = ‖g w - g w₀ - L (w - w₀) + L (w - w₀)‖ := by rw [sub_add_cancel]
        _ ≤ ‖g w - g w₀ - L (w - w₀)‖ + ‖L (w - w₀)‖ := norm_add_le _ _
        _ ≤ (d - ‖L‖) * ‖w - w₀‖ + ‖L‖ * ‖w - w₀‖ :=
          add_le_add hw (L.le_opNorm _)
        _ = _ := by ring
    have hpre : ∀ᶠ y in 𝓝 x, ‖g (φ y) - g w₀‖ ≤ d * ‖φ y - w₀‖ :=
      hφ.eventually hLip'
    have hlow : ∀ᶠ y in 𝓝 x, ‖φ y - w₀‖ₑ ≤ C * edist x y := by
      simpa only [φ, w₀, ← map_sub] using eventually_frozen_chord_le_edist I x C hC
    apply hSlope (d * (C : ℝ)) hCd1
    filter_upwards [hpre, hlow, extChartAt_source_mem_nhds (I := I) x] with y hy hlowY hyS
    rw [edist_dist, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg] at hlowY
    have hlow' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlowY
    rw [hnorm_sub, hφ' y hyS, abs_sub_comm] at hy
    calc
      f x - f y ≤ |f x - f y| := le_abs_self _
      _ ≤ d * ‖φ y - w₀‖ := hy
      _ ≤ d * ((C : ℝ) * dist x y) := mul_le_mul_of_nonneg_left hlow' hd0.le
      _ = _ := by ring


end OMA.S_mo_473603

end

section

open Bundle Filter MeasureTheory Manifold
open scoped ContDiff Topology

namespace OMA.S_mo_473603

theorem positive_dimension_has_strict_contraction
    {n : ℕ} {M : Type*} [MetricSpace M] [SecondCountableTopology M] [Nonempty M]
    [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    [IsContinuousRiemannianBundle (Model n) (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Model n) M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    (hμ : HasVolumeNullSets (n := n) μ) (hn : 0 < n) :
    ∃ F : M → ℝ, LipschitzWith 1 F ∧
      (∀ x y, x ≠ y → |F x - F y| < dist x y) ∧
      ∀ᵐ x ∂μ, MDifferentiableAt 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) F x ∧
        ‖mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) F x‖ = 1 := by
  obtain ⟨o⟩ := ‹Nonempty M›
  have hL : LipschitzWith 1 (fun y => dist y o) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_dist_sub_le x y o
  apply exists_strict_manifold_contraction_of_unit_radial_differential μ hμ hL
  filter_upwards [radial_distance_mdifferentiable_off_center_ae hn μ hμ o] with x hx
  refine ⟨hx.2, norm_mfderiv_real_eq_one_of_anchored_slope hx.2 hL ?_⟩
  intro c hc
  exact no_anchored_slope_lt_one (n := n) o x hx.1 hc

end OMA.S_mo_473603

open OMA.S_mo_473603

theorem OMA.solution : type_of% @OMA.S_mo_473603.main := by
  intro n M _ _ _ _ _ _ _ _ _ _ _ μ hμ
  constructor
  · have : IsContinuousRiemannianBundle (Model n) (fun x : M => TangentSpace 𝓘(ℝ, Model n) x) := by
      obtain ⟨g, hg, hinner⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
        (IB := 𝓘(ℝ, Model n)) (n := ∞) (F := Model n)
        (E := fun x : M => TangentSpace 𝓘(ℝ, Model n) x)
      exact ⟨g, hg.continuous, hinner⟩
    exact positive_dimension_has_strict_contraction μ hμ
  · rintro ⟨f, _, _, hf⟩
    exact unit_mfderiv_implies_pos_dimension μ hμ f (hf.mono fun _ hx => hx.2)

end
