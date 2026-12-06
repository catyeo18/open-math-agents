import OMAStatements.S_mo_336283

namespace OMA.P_mo_336283

open MeasureTheory Filter Topology

private lemma measurable_ereal_toReal : Measurable EReal.toReal := by
  classical
  intro s hs
  have h1 : EReal.toReal ⁻¹' s =
      ((Real.toEReal '' s) ∪ (if (0 : ℝ) ∈ s then ({⊥, ⊤} : Set EReal) else ∅)) := by
    ext x
    cases x using EReal.rec with
    | bot => by_cases h0 : (0 : ℝ) ∈ s <;> simp [h0]
    | top => by_cases h0 : (0 : ℝ) ∈ s <;> simp [h0]
    | coe r =>
      simp only [Set.mem_preimage, EReal.toReal_coe, Set.mem_union, Set.mem_image]
      constructor
      · intro hr; left; exact ⟨r, hr, rfl⟩
      · rintro (⟨y, hy, hyr⟩ | hbot)
        · exact EReal.coe_eq_coe_iff.mp hyr ▸ hy
        · split_ifs at hbot <;> simp at hbot
  rw [h1]
  refine MeasurableSet.union ?_ ?_
  · exact EReal.measurableEmbedding_coe.measurableSet_image.mpr hs
  · split_ifs
    · exact (measurableSet_singleton ⊥).union (measurableSet_singleton ⊤)
    · exact MeasurableSet.empty

private lemma lp_tendstoInMeasure {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → Lp ℝ 2 μ} {L : Lp ℝ 2 μ} (hf : Tendsto f atTop (nhds L)) :
    TendstoInMeasure μ (fun n => (f n : X → ℝ)) atTop (L : X → ℝ) := by
  intro ε hε
  by_cases htop : ε = ⊤
  · subst htop
    have hemp : ∀ n, { x | (⊤ : ENNReal) ≤ edist ((f n : X → ℝ) x) (L x) } = ∅ := fun n => by
      ext x
      simp
    simp_rw [hemp, measure_empty]
    exact tendsto_const_nhds (x := (0 : ENNReal))
  · let δ : ℝ := ε.toReal
    have hδ_pos : 0 < δ := ENNReal.toReal_pos hε.ne' htop
    have hε_eq : ENNReal.ofReal δ = ε := ENNReal.ofReal_toReal htop
    have hnorm : Tendsto (fun n => dist (f n) L) atTop (nhds 0) :=
      tendsto_iff_dist_tendsto_zero.mp hf
    have hlim : Tendsto (fun n => ENNReal.ofReal ((dist (f n) L / δ) ^ 2)) atTop (nhds 0) := by
      have hsub : Tendsto (fun n => (dist (f n) L / δ) ^ 2) atTop (nhds 0) := by
        simpa using (hnorm.div_const δ).pow 2
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => (bot_le : (0 : ENNReal) ≤ _)) (fun n => ?_)
    let gn : X → ℝ := (Lp.aestronglyMeasurable (f n)).aemeasurable.mk (f n)
    let gL : X → ℝ := (Lp.aestronglyMeasurable L).aemeasurable.mk L
    have hgn_meas : Measurable gn := (Lp.aestronglyMeasurable (f n)).aemeasurable.measurable_mk
    have hgL_meas : Measurable gL := (Lp.aestronglyMeasurable L).aemeasurable.measurable_mk
    have hgn_ae : (f n : X → ℝ) =ᵐ[μ] gn := (Lp.aestronglyMeasurable (f n)).aemeasurable.ae_eq_mk
    have hgL_ae : (L : X → ℝ) =ᵐ[μ] gL := (Lp.aestronglyMeasurable L).aemeasurable.ae_eq_mk
    let A : Set X := { x | ε ≤ edist ((f n : X → ℝ) x) (L x) }
    let B : Set X := { x | ε ≤ ‖gn x - gL x‖ₑ }
    let N1 : Set X := { x | (f n : X → ℝ) x ≠ gn x }
    let N2 : Set X := { x | (L : X → ℝ) x ≠ gL x }
    have hN1 : μ N1 = 0 := ae_iff.mp hgn_ae
    have hN2 : μ N2 = 0 := ae_iff.mp hgL_ae
    have hsub_set : A ⊆ B ∪ (N1 ∪ N2) := by
      intro x hxA
      by_cases h1 : (f n : X → ℝ) x = gn x
      · by_cases h2 : (L : X → ℝ) x = gL x
        · left
          change ε ≤ ‖gn x - gL x‖ₑ
          rw [← h1, ← h2, ← edist_eq_enorm_sub]
          exact hxA
        · right; right; exact h2
      · right; left; exact h1
    have hμA_le : μ A ≤ μ B := by
      calc
        μ A ≤ μ (B ∪ (N1 ∪ N2)) := measure_mono hsub_set
        _ ≤ μ B + μ (N1 ∪ N2) := measure_union_le _ _
        _ ≤ μ B + (μ N1 + μ N2) := add_le_add le_rfl (measure_union_le _ _)
        _ = μ B := by simp [hN1, hN2]
    have hB_meas : MeasurableSet B :=
      measurableSet_le measurable_const (hgn_meas.sub hgL_meas).enorm
    have hmarkov : ENNReal.ofReal (δ ^ 2) * μ B ≤
        eLpNorm (fun x => gn x - gL x) 2 μ ^ (2 : ℕ) := by
      have hle_lint : (ENNReal.ofReal δ) ^ (2 : ℕ) * μ B ≤
          ∫⁻ x, ‖gn x - gL x‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [← setLIntegral_const B]
        refine le_trans (setLIntegral_mono' hB_meas fun x hx => ?_) (setLIntegral_le_lintegral _ _)
        simp only [B, Set.mem_ofPred_eq, ← hε_eq] at hx
        calc
          ENNReal.ofReal δ ^ (2 : ℕ)
              = ENNReal.ofReal δ ^ (2 : ℝ) := by norm_cast
          _ ≤ ‖gn x - gL x‖ₑ ^ (2 : ℝ) := ENNReal.rpow_le_rpow hx (by norm_num)
      have hl : ∫⁻ x, ‖gn x - gL x‖ₑ ^ (2 : ℝ) ∂μ =
          eLpNorm (fun x => gn x - gL x) 2 μ ^ (2 : ℕ) := by
        have hdef := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ)
          (f := fun x => gn x - gL x) (p := 2) (by norm_num) (by norm_num)
        simp only [ENNReal.toReal_ofNat] at hdef
        rw [hdef, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      rw [ENNReal.ofReal_pow hδ_pos.le]
      exact hle_lint.trans_eq hl
    have heLp_eq : eLpNorm (fun x => gn x - gL x) 2 μ =
        ENNReal.ofReal (dist (f n) L) := by
      have hae : (fun x => gn x - gL x) =ᵐ[μ] (↑(f n - L) : X → ℝ) :=
        (hgn_ae.symm.sub hgL_ae.symm).trans (Lp.coeFn_sub (f n) L).symm
      rw [eLpNorm_congr_ae hae, ← ENNReal.ofReal_toReal (Lp.memLp (f n - L)).eLpNorm_ne_top,
        ← Lp.norm_def, ← dist_eq_norm]
    have hmul_le : μ B * ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (dist (f n) L ^ 2) := by
      rw [mul_comm]
      calc
        ENNReal.ofReal (δ ^ 2) * μ B
            ≤ eLpNorm (fun x => gn x - gL x) 2 μ ^ (2 : ℕ) := hmarkov
        _ = ENNReal.ofReal (dist (f n) L) ^ (2 : ℕ) := by rw [heLp_eq]
        _ = ENNReal.ofReal (dist (f n) L ^ 2) := (ENNReal.ofReal_pow dist_nonneg 2).symm
    have hposδ2 : ENNReal.ofReal (δ ^ 2) ≠ 0 := by positivity
    have hfinδ2 : ENNReal.ofReal (δ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← ENNReal.le_div_iff_mul_le (Or.inl hposδ2) (Or.inl hfinδ2)] at hmul_le
    refine hμA_le.trans (hmul_le.trans_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    ring

private lemma part1 {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure X) [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (U : Ω → Lp ℝ 2 μ) (hU : Measurable[_, borel (Lp ℝ 2 μ)] U) :
    ∃ u : Ω × X → ℝ, Measurable u ∧ ∀ ω, (fun x => u (ω, x)) =ᵐ[μ] U ω := by
  classical
  obtain ⟨e, he⟩ := TopologicalSpace.exists_dense_seq (Lp ℝ 2 μ)
  let B : ℕ → ℕ → Set (Lp ℝ 2 μ) := fun n k => Metric.ball (e k) ((1 / 2 : ℝ) ^ n)
  let D : ℕ → ℕ → Set (Lp ℝ 2 μ) := fun n k => B n k \ ⋃ j < k, B n j
  have hB_meas : ∀ n k, MeasurableSet[borel (Lp ℝ 2 μ)] (B n k) := fun n k => by
    let : MeasurableSpace (Lp ℝ 2 μ) := borel (Lp ℝ 2 μ)
    have : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
    exact Metric.isOpen_ball.measurableSet
  have hD_meas : ∀ n k, MeasurableSet[borel (Lp ℝ 2 μ)] (D n k) := fun n k =>
    (hB_meas n k).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ => hB_meas n j)
  have hcover : ∀ n ω, ∃ k, U ω ∈ B n k := by
    intro n ω
    have hpos : 0 < (1 / 2 : ℝ) ^ n := by positivity
    obtain ⟨y, hy, ⟨k, rfl⟩⟩ := he.inter_open_nonempty (Metric.ball (U ω) ((1 / 2 : ℝ) ^ n))
      Metric.isOpen_ball ⟨U ω, Metric.mem_ball_self hpos⟩
    exact ⟨k, Metric.mem_ball_comm.mp hy⟩
  let idx : ℕ → Ω → ℕ := fun n ω => Nat.find (hcover n ω)
  have hidx_eq : ∀ n k, { ω | idx n ω = k } = U ⁻¹' D n k := by
    intro n k
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, D, Set.mem_sdiff, Set.mem_iUnion, exists_prop]
    rw [Nat.find_eq_iff]
    simp only [not_exists, not_and]
  have hidx_meas : ∀ n k, MeasurableSet { ω | idx n ω = k } := by
    intro n k
    rw [hidx_eq n k]
    exact hU (hD_meas n k)
  let rep : ℕ → X → ℝ := fun k => (Lp.aestronglyMeasurable (e k)).aemeasurable.mk (e k)
  have hrep_meas : ∀ k, Measurable (rep k) :=
    fun k => (Lp.aestronglyMeasurable (e k)).aemeasurable.measurable_mk
  have hrep_ae : ∀ k, (e k : X → ℝ) =ᵐ[μ] rep k :=
    fun k => (Lp.aestronglyMeasurable (e k)).aemeasurable.ae_eq_mk
  let useq : ℕ → Ω × X → ℝ := fun n p => rep (idx n p.1) p.2
  have huseq_meas : ∀ n, Measurable (useq n) := by
    intro n
    intro s hs
    have hpre : useq n ⁻¹' s = ⋃ k : ℕ, { ω | idx n ω = k } ×ˢ (rep k ⁻¹' s) := by
      ext ⟨ω, x⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, useq]
      constructor
      · intro hx; exact ⟨idx n ω, rfl, hx⟩
      · rintro ⟨k, rfl, hx⟩; exact hx
    rw [hpre]
    exact MeasurableSet.iUnion fun k => (hidx_meas n k).prod (hrep_meas k hs)
  let u : Ω × X → ℝ := fun p => (Filter.liminf (fun n => (useq n p : EReal)) atTop).toReal
  have hu_meas : Measurable u := by
    refine measurable_ereal_toReal.comp ?_
    exact Measurable.liminf fun n => continuous_coe_real_ereal.measurable.comp (huseq_meas n)
  refine ⟨u, hu_meas, fun ω => ?_⟩
  have hdist_U : ∀ n, dist (e (idx n ω)) (U ω) < (1 / 2 : ℝ) ^ n := fun n => by
    have h : U ω ∈ B n (idx n ω) := Nat.find_spec (hcover n ω)
    dsimp only [B] at h
    rwa [Metric.mem_ball, dist_comm] at h
  have hdist_step : ∀ n, dist (e (idx (n + 1) ω)) (e (idx n ω)) < 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    calc
      dist (e (idx (n + 1) ω)) (e (idx n ω))
          ≤ dist (e (idx (n + 1) ω)) (U ω) + dist (U ω) (e (idx n ω)) := dist_triangle _ _ _
      _ < (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ n := by
          rw [dist_comm (U ω)]; exact add_lt_add (hdist_U (n + 1)) (hdist_U n)
      _ ≤ 2 * (1 / 2 : ℝ) ^ n := by
          rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  let A : ℕ → Set X := fun n =>
    { x | (3 / 4 : ℝ) ^ n ≤ ‖useq (n + 1) (ω, x) - useq n (ω, x)‖ }
  have hA_meas_sum : ∑' n, μ (A n) ≠ ⊤ := by
    have hterm : ∀ n, μ (A n) ≤ ENNReal.ofReal (4 * (4 / 9 : ℝ) ^ n) := by
      intro n
      let fdiff : Lp ℝ 2 μ := e (idx (n + 1) ω) - e (idx n ω)
      have hae : (fun x => useq (n + 1) (ω, x) - useq n (ω, x)) =ᵐ[μ] (fdiff : X → ℝ) := by
        have h1 : (fun x => useq (n + 1) (ω, x)) =ᵐ[μ] (e (idx (n + 1) ω) : X → ℝ) :=
          (hrep_ae (idx (n + 1) ω)).symm
        have h2 : (fun x => useq n (ω, x)) =ᵐ[μ] (e (idx n ω) : X → ℝ) :=
          (hrep_ae (idx n ω)).symm
        have h3 : (e (idx (n + 1) ω) - e (idx n ω) : X → ℝ) =ᵐ[μ] (fdiff : X → ℝ) :=
          (Lp.coeFn_sub (e (idx (n + 1) ω)) (e (idx n ω))).symm
        exact (h1.sub h2).trans h3
      have heLp_eq : eLpNorm (fun x => useq (n + 1) (ω, x) - useq n (ω, x)) 2 μ =
          eLpNorm (fdiff : X → ℝ) 2 μ := eLpNorm_congr_ae hae
      have heLp_dist : (eLpNorm (fdiff : X → ℝ) 2 μ).toReal < 2 * (1 / 2 : ℝ) ^ n := by
        have h := hdist_step n
        rwa [dist_eq_norm, Lp.norm_def] at h
      have hposδ : (0 : ℝ) < (3 / 4 : ℝ) ^ n := by positivity
      have hmarkov : (ENNReal.ofReal ((3 / 4 : ℝ) ^ n)) ^ (2 : ℕ) * μ (A n) ≤
          (eLpNorm (fun x => useq (n + 1) (ω, x) - useq n (ω, x)) 2 μ) ^ (2 : ℕ) := by
        have hle_lint : (ENNReal.ofReal ((3 / 4 : ℝ) ^ n)) ^ (2 : ℕ) * μ (A n) ≤
            ∫⁻ x, ‖useq (n + 1) (ω, x) - useq n (ω, x)‖ₑ ^ (2 : ℝ) ∂μ := by
          rw [← setLIntegral_const (A n)]
          refine le_trans (setLIntegral_mono' (by
              have hm : Measurable (fun x => useq (n + 1) (ω, x) - useq n (ω, x)) :=
                ((huseq_meas (n + 1)).comp (measurable_const.prodMk measurable_id)).sub
                  ((huseq_meas n).comp (measurable_const.prodMk measurable_id))
              exact measurableSet_le measurable_const hm.norm)
            fun x hx => ?_) (setLIntegral_le_lintegral _ _)
          simp only [A, Set.mem_ofPred_eq] at hx
          have h1 : ENNReal.ofReal ((3 / 4 : ℝ) ^ n) ≤ ‖useq (n + 1) (ω, x) - useq n (ω, x)‖ₑ := by
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal hx
          calc
            ENNReal.ofReal ((3 / 4 : ℝ) ^ n) ^ (2 : ℕ)
                = ENNReal.ofReal ((3 / 4 : ℝ) ^ n) ^ (2 : ℝ) := by norm_cast
            _ ≤ ‖useq (n + 1) (ω, x) - useq n (ω, x)‖ₑ ^ (2 : ℝ) :=
              ENNReal.rpow_le_rpow h1 (by norm_num)
        have hl : ∫⁻ x, ‖useq (n + 1) (ω, x) - useq n (ω, x)‖ₑ ^ (2 : ℝ) ∂μ =
            eLpNorm (fun x => useq (n + 1) (ω, x) - useq n (ω, x)) 2 μ ^ (2 : ℕ) := by
          have hdef := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ)
            (f := fun x => useq (n + 1) (ω, x) - useq n (ω, x)) (p := 2) (by norm_num) (by norm_num)
          simp only [ENNReal.toReal_ofNat] at hdef
          rw [hdef, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
        exact hle_lint.trans_eq hl
      have heLp_le : eLpNorm (fun x => useq (n + 1) (ω, x) - useq n (ω, x)) 2 μ ≤
          ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) := by
        rw [heLp_eq]
        have hfin : eLpNorm (fdiff : X → ℝ) 2 μ ≠ ⊤ := (Lp.memLp fdiff).eLpNorm_ne_top
        exact (ENNReal.le_ofReal_iff_toReal_le hfin (by positivity)).mpr heLp_dist.le
      have hmul_le : ENNReal.ofReal (((3 / 4 : ℝ) ^ n) ^ 2) * μ (A n) ≤
          ENNReal.ofReal ((2 * (1 / 2 : ℝ) ^ n) ^ 2) := by
        calc
          ENNReal.ofReal (((3 / 4 : ℝ) ^ n) ^ 2) * μ (A n)
              = (ENNReal.ofReal ((3 / 4 : ℝ) ^ n)) ^ (2 : ℕ) * μ (A n) := by
                rw [ENNReal.ofReal_pow (by positivity)]
          _ ≤ (eLpNorm (fun x => useq (n + 1) (ω, x) - useq n (ω, x)) 2 μ) ^ (2 : ℕ) := hmarkov
          _ ≤ (ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n)) ^ (2 : ℕ) :=
            pow_le_pow_left' heLp_le 2
          _ = ENNReal.ofReal ((2 * (1 / 2 : ℝ) ^ n) ^ 2) :=
            (ENNReal.ofReal_pow (by positivity) 2).symm
      have hpos2 : ENNReal.ofReal (((3 / 4 : ℝ) ^ n) ^ 2) ≠ 0 := by positivity
      have hfin2 : ENNReal.ofReal (((3 / 4 : ℝ) ^ n) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hpos2) (Or.inl hfin2)] at hmul_le
      refine hmul_le.trans_eq ?_
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      calc
        (2 * (1 / 2 : ℝ) ^ n) ^ 2 / ((3 / 4 : ℝ) ^ n) ^ 2
            = 4 * (((1 / 2 : ℝ) ^ n) ^ 2 / ((3 / 4 : ℝ) ^ n) ^ 2) := by ring
        _ = 4 * ((4 / 9 : ℝ) ^ n) := by
          rw [← div_pow, ← div_pow, ← pow_mul, mul_comm n 2, pow_mul]
          congr 2
          norm_num
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
    let r : NNReal := ⟨4 / 9, by norm_num⟩
    have hgeom : Summable (fun n : ℕ => r ^ n) := by
      refine NNReal.summable_coe.mp ?_
      have hcoe : (fun n : ℕ => ((r ^ n : NNReal) : ℝ)) = fun n => (4 / 9 : ℝ) ^ n := by
        funext n
        rw [NNReal.coe_pow]
        rfl
      rw [hcoe]
      exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsum : Summable (fun n : ℕ => (4 : NNReal) * r ^ n) := hgeom.mul_left 4
    have hne := ENNReal.tsum_coe_ne_top_iff_summable.mpr hsum
    have heq_tsum : (∑' n, ENNReal.ofReal (4 * (4 / 9 : ℝ) ^ n)) =
        ∑' n, ((4 * r ^ n : NNReal) : ENNReal) := by
      refine tsum_congr fun n => ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
    rw [heq_tsum]
    exact hne
  have hae_lim : ∀ᵐ x ∂μ, ∃ L : ℝ, Tendsto (fun n => useq n (ω, x)) atTop (nhds L) := by
    have hbc := measure_limsup_atTop_eq_zero hA_meas_sum
    have hnot : ∀ᵐ x ∂μ, x ∉ Filter.limsup A atTop := (ae_iff.mpr (by simpa using hbc))
    filter_upwards [hnot] with x hx
    have hfreq : ∃ N, ∀ n ≥ N, ‖useq (n + 1) (ω, x) - useq n (ω, x)‖ < (3 / 4 : ℝ) ^ n := by
      have hx' : ∀ᶠ n in atTop, x ∉ A n := by
        simpa [Filter.limsup_eq_iInf_iSup_of_nat] using hx
      rcases Filter.eventually_atTop.mp hx' with ⟨N, hN⟩
      exact ⟨N, fun n hn => lt_of_not_ge (hN n hn)⟩
    rcases hfreq with ⟨N, hN⟩
    have hcauchy : CauchySeq (fun n => useq (n + N) (ω, x)) := by
      refine cauchySeq_of_le_geometric (3 / 4 : ℝ) ((3 / 4 : ℝ) ^ N) (by norm_num) fun n => ?_
      rw [dist_eq_norm, norm_sub_rev]
      have hidx : n + 1 + N = n + N + 1 := by omega
      calc
        ‖useq (n + 1 + N) (ω, x) - useq (n + N) (ω, x)‖
            = ‖useq (n + N + 1) (ω, x) - useq (n + N) (ω, x)‖ := by rw [hidx]
        _ ≤ (3 / 4 : ℝ) ^ (n + N) := (hN (n + N) (Nat.le_add_left N n)).le
        _ = (3 / 4 : ℝ) ^ N * (3 / 4 : ℝ) ^ n := by rw [pow_add, mul_comm]
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨L, (tendsto_add_atTop_iff_nat N).mp hL⟩
  have htm : TendstoInMeasure μ (fun n x => useq n (ω, x)) atTop (U ω) := by
    have ht : Tendsto (fun n => e (idx n ω)) atTop (nhds (U ω)) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun n => (hdist_U n).le) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
    have htm_e := lp_tendstoInMeasure ht
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htm_e ε hε)
      (fun _ => (bot_le : (0 : ENNReal) ≤ _)) (fun n => ?_)
    have hsub_set : { x | ε ≤ edist (useq n (ω, x)) (U ω x) } ⊆
        { x | ε ≤ edist ((e (idx n ω) : X → ℝ) x) (U ω x) } ∪
          { x | (e (idx n ω) : X → ℝ) x ≠ useq n (ω, x) } := by
      intro x hx
      by_cases h : (e (idx n ω) : X → ℝ) x = useq n (ω, x)
      · left
        change ε ≤ edist ((e (idx n ω) : X → ℝ) x) (U ω x)
        rw [h]
        exact hx
      · right; exact h
    have hnull : μ { x | (e (idx n ω) : X → ℝ) x ≠ useq n (ω, x) } = 0 :=
      ae_iff.mp (hrep_ae (idx n ω))
    calc
      μ { x | ε ≤ edist (useq n (ω, x)) (U ω x) }
          ≤ μ ({ x | ε ≤ edist ((e (idx n ω) : X → ℝ) x) (U ω x) } ∪
              { x | (e (idx n ω) : X → ℝ) x ≠ useq n (ω, x) }) := measure_mono hsub_set
      _ ≤ μ { x | ε ≤ edist ((e (idx n ω) : X → ℝ) x) (U ω x) } +
            μ { x | (e (idx n ω) : X → ℝ) x ≠ useq n (ω, x) } := measure_union_le _ _
      _ = μ { x | ε ≤ edist ((e (idx n ω) : X → ℝ) x) (U ω x) } := by simp [hnull]
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := htm.exists_seq_tendsto_ae
  filter_upwards [hae_lim, hφ_ae] with x ⟨L, hL⟩ hUφ
  have hlim_u : u (ω, x) = L := by
    dsimp [u]
    have hL' : Tendsto (fun n => (useq n (ω, x) : EReal)) atTop (nhds (L : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp hL
    rw [hL'.liminf_eq, EReal.toReal_coe]
  have hL_U : L = U ω x := tendsto_nhds_unique (hL.comp hφ_mono.tendsto_atTop) hUφ
  exact hlim_u.trans hL_U

private lemma part2 {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure X) (U : Ω → Lp ℝ 2 μ) (hU : Measurable[_, borel (Lp ℝ 2 μ)] U) :
    MeasurableSet { ω | ∀ᵐ x ∂μ, 0 ≤ U ω x } := by
  let : MeasurableSpace (Lp ℝ 2 μ) := borel (Lp ℝ 2 μ)
  have : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  let S : Set (Lp ℝ 2 μ) := { f | ∀ᵐ x ∂μ, 0 ≤ f x }
  have hS_closed : IsClosed S := by
    refine isSeqClosed_iff_isClosed.mp ?_
    intro f L hf hL
    obtain ⟨φ, _, hφ_ae⟩ := (lp_tendstoInMeasure hL).exists_seq_tendsto_ae
    have hae : ∀ᵐ x ∂μ, ∀ k, 0 ≤ f (φ k) x := ae_all_iff.mpr fun k => hf (φ k)
    filter_upwards [hae, hφ_ae] with x hfx hlim
    exact ge_of_tendsto hlim (Eventually.of_forall hfx)
  exact hU hS_closed.measurableSet

private lemma part3 {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (U : Ω → Lp ℝ 2 μ) (hU : Measurable[_, borel (Lp ℝ 2 μ)] U)
    (c : ℝ) :
    MeasurableSet { ω | ∀ᵐ x ∂μ, U ω x < c } := by
  let : MeasurableSpace (Lp ℝ 2 μ) := borel (Lp ℝ 2 μ)
  have : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  let ψ : ℕ → ℝ → ℝ := fun m y => min 1 (max 0 ((m + 1 : ℝ) * (y - c) + 1))
  have hψ_cont : ∀ m, Continuous (ψ m) := fun m =>
    continuous_const.min (continuous_const.max
      ((continuous_const.mul (continuous_id.sub continuous_const)).add continuous_const))
  have hψ_nonneg : ∀ m y, 0 ≤ ψ m y := fun m y =>
    le_min zero_le_one (le_max_left _ _)
  have hψ_le_one : ∀ m y, ψ m y ≤ 1 := fun m y => min_le_left _ _
  have hψ_tendsto : ∀ y, Tendsto (fun m => ψ m y) atTop (nhds (if c ≤ y then (1 : ℝ) else 0)) := by
    intro y
    by_cases hy : c ≤ y
    · rw [if_pos hy]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_)
      have hge : 1 ≤ (m + 1 : ℝ) * (y - c) + 1 := by
        nlinarith [show (0 : ℝ) ≤ m by positivity, sub_nonneg.mpr hy]
      dsimp [ψ]
      rw [max_eq_right (le_trans zero_le_one hge), min_eq_left hge]
    · rw [if_neg hy]
      have hlt : y < c := not_le.mp hy
      have hneg : Tendsto (fun m : ℕ => (m + 1 : ℝ) * (y - c) + 1) atTop atBot := by
        have hsub : y - c < 0 := sub_neg.mpr hlt
        exact Filter.tendsto_atTop_atBot.mpr fun b => by
          obtain ⟨M, hM⟩ := exists_nat_gt ((b - 1) / (y - c))
          refine ⟨M, fun m hm => ?_⟩
          have hm' : (M : ℝ) ≤ m := by exact_mod_cast hm
          have : (b - 1) / (y - c) < m + 1 := lt_of_lt_of_le hM (by linarith)
          have hmul := mul_lt_mul_of_neg_right this hsub
          rw [div_mul_cancel₀ _ (ne_of_lt hsub)] at hmul
          linarith
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hneg.eventually (Filter.eventually_le_atBot 0)] with m hm
      dsimp [ψ]
      rw [max_eq_left hm, min_eq_right zero_le_one]
  let ν : ℕ → Measure X := sfiniteSeq μ
  have hν_fin : ∀ n, IsFiniteMeasure (ν n) := fun n => isFiniteMeasure_sfiniteSeq (μ := μ) n
  have hν_le : ∀ n, ν n ≤ μ := fun n => by
    conv_rhs => rw [← sum_sfiniteSeq μ]
    exact Measure.le_sum _ _
  have hF_cont : ∀ n m, Continuous (fun f : Lp ℝ 2 μ => ∫ x, ψ m (f x) ∂(ν n)) := by
    intro n m
    have : IsFiniteMeasure (ν n) := hν_fin n
    refine continuous_iff_seqContinuous.mpr ?_
    intro f L hL
    by_contra hnt
    rw [Metric.tendsto_atTop] at hnt
    push Not at hnt
    obtain ⟨ε, hε, hfreq⟩ := hnt
    have hex : ∀ k : ℕ, ∃ j ≥ k, ε ≤ dist (∫ x, ψ m (f j x) ∂(ν n)) (∫ x, ψ m (L x) ∂(ν n)) :=
      fun k => hfreq k
    choose φ hφ_ge hφ_dist using hex
    let seq : ℕ → ℕ := Nat.rec 0 (fun _ prev => φ (prev + 1))
    have hseq_strict : StrictMono seq := strictMono_nat_of_lt_succ fun k =>
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hφ_ge _)
    have hL_sub : Tendsto (fun k => f (seq k)) atTop (nhds L) :=
      hL.comp hseq_strict.tendsto_atTop
    have htm_μ : TendstoInMeasure μ (fun k x => f (seq k) x) atTop (L : X → ℝ) :=
      lp_tendstoInMeasure hL_sub
    have htm_ν : TendstoInMeasure (ν n) (fun k x => f (seq k) x) atTop (L : X → ℝ) := by
      intro δ hδ
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htm_μ δ hδ)
        (fun _ => (bot_le : (0 : ENNReal) ≤ _)) (fun k => hν_le n _)
    obtain ⟨η, hη_mono, hη_ae⟩ := htm_ν.exists_seq_tendsto_ae
    have hlim_int : Tendsto (fun k => ∫ x, ψ m (f (seq (η k)) x) ∂(ν n)) atTop
        (nhds (∫ x, ψ m (L x) ∂(ν n))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
        (integrable_const 1) ?_ ?_
      · intro k
        exact ((hψ_cont m).measurable.comp_aemeasurable
          ((Lp.aestronglyMeasurable _).aemeasurable.mono_measure (hν_le n))).aestronglyMeasurable
      · intro k
        exact Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (hψ_nonneg m _)]
          exact hψ_le_one m _
      · filter_upwards [hη_ae] with x hx
        exact (hψ_cont m).continuousAt.tendsto.comp hx
    rw [Metric.tendsto_atTop] at hlim_int
    obtain ⟨K, hK⟩ := hlim_int ε hε
    -- `seq (η (K + 1))` for `K + 1 ≥ 1` has `seq (t + 1) = φ (seq t + 1)`
    have heta_pos : 0 < η (K + 1) := lt_of_le_of_lt (Nat.zero_le _) (hη_mono (Nat.lt_succ_self K))
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt heta_pos)
    have hseq_step : seq (t + 1) = φ (seq t + 1) := rfl
    have ht' : t + 1 = η (K + 1) := ht.symm
    have hge2 := hφ_dist (seq t + 1)
    rw [← hseq_step, ht'] at hge2
    exact not_le_of_gt (hK (K + 1) (Nat.le_succ K)) hge2
  have hset_eq : { f : Lp ℝ 2 μ | ∀ᵐ x ∂μ, f x < c } =
      ⋂ n : ℕ, ⋂ k : ℕ, ⋃ m : ℕ,
        { f : Lp ℝ 2 μ | ∫ x, ψ m (f x) ∂(ν n) < 1 / (k + 1 : ℝ) } := by
    ext f
    let g : X → ℝ := (Lp.aestronglyMeasurable f).aemeasurable.mk f
    have hg_meas : Measurable g := (Lp.aestronglyMeasurable f).aemeasurable.measurable_mk
    have hg_ae : (f : X → ℝ) =ᵐ[μ] g := (Lp.aestronglyMeasurable f).aemeasurable.ae_eq_mk
    let S : Set X := { x | c ≤ g x }
    have hS_meas : MeasurableSet S := measurableSet_le measurable_const hg_meas
    have hS_not_lt : { x | ¬ (g x < c) } = S := by ext x; exact not_lt
    have hμ_iff : (∀ᵐ x ∂μ, f x < c) ↔ ∀ n : ℕ, ∀ᵐ x ∂(ν n), g x < c := by
      have h1 : (∀ᵐ x ∂μ, f x < c) ↔ ∀ᵐ x ∂μ, g x < c := by
        refine eventually_congr ?_
        filter_upwards [hg_ae] with x hx
        simp only [hx]
      have h2 : (∀ᵐ x ∂μ, g x < c) ↔ ∀ n : ℕ, ∀ᵐ x ∂(ν n), g x < c := by
        rw [ae_iff, hS_not_lt]
        have hsum : μ S = ∑' n, ν n S := by
          conv_lhs => rw [← sum_sfiniteSeq μ]
          exact Measure.sum_apply ν hS_meas
        rw [hsum, ENNReal.tsum_eq_zero]
        refine forall_congr' fun n => ?_
        rw [ae_iff, hS_not_lt]
      exact h1.trans h2
    have hn_iff : ∀ n : ℕ, (∀ᵐ x ∂(ν n), g x < c) ↔
        ∀ k : ℕ, ∃ m : ℕ, ∫ x, ψ m (f x) ∂(ν n) < 1 / (k + 1 : ℝ) := by
      intro n
      have : IsFiniteMeasure (ν n) := hν_fin n
      have hg_ae_ν : ∀ᵐ x ∂(ν n), f x = g x :=
        ae_iff.mpr (le_zero_iff.mp ((hν_le n _).trans_eq (ae_iff.mp hg_ae)))
      have hint_eq : ∀ m, ∫ x, ψ m (f x) ∂(ν n) = ∫ x, ψ m (g x) ∂(ν n) := fun m => by
        refine integral_congr_ae ?_
        filter_upwards [hg_ae_ν] with x hx
        rw [hx]
      simp_rw [hint_eq]
      have hind_int : Integrable (S.indicator (1 : X → ℝ)) (ν n) :=
        (integrable_const (1 : ℝ)).indicator hS_meas
      have hind_val : ∫ x, S.indicator (1 : X → ℝ) x ∂(ν n) = (ν n).real S :=
        integral_indicator_one hS_meas
      constructor
      · intro hlt k
        have hS_zero : ν n S = 0 := by
          rwa [ae_iff, hS_not_lt] at hlt
        have hind_zero : ∫ x, S.indicator (1 : X → ℝ) x ∂(ν n) = 0 := by
          rw [hind_val, Measure.real_def, hS_zero, ENNReal.toReal_zero]
        have hlim : Tendsto (fun m => ∫ x, ψ m (g x) ∂(ν n)) atTop (nhds 0) := by
          rw [← hind_zero]
          refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
            (integrable_const 1) ?_ ?_
          · intro m
            exact ((hψ_cont m).measurable.comp hg_meas).aestronglyMeasurable
          · intro m
            exact Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (hψ_nonneg m _)]
              exact hψ_le_one m _
          · refine Eventually.of_forall fun x => ?_
            have hind : S.indicator (1 : X → ℝ) x = if c ≤ g x then (1 : ℝ) else 0 := by
              simp only [Set.indicator, Pi.one_apply, S, Set.mem_ofPred_eq]
            rw [hind]
            exact hψ_tendsto (g x)
        exact (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ)))).exists
      · intro hsmall
        have hreal_zero : (ν n).real S = 0 := by
          refine le_antisymm ?_ (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg)
          refine le_of_forall_pos_le_add fun ε hε => ?_
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
          obtain ⟨m, hm⟩ := hsmall k
          have hψ_int : Integrable (fun x => ψ m (g x)) (ν n) := by
            refine (integrable_const (1 : ℝ)).mono'
              ((hψ_cont m).measurable.comp hg_meas).aestronglyMeasurable ?_
            exact Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (hψ_nonneg m _)]
              exact hψ_le_one m _
          have hmono : ∫ x, S.indicator (1 : X → ℝ) x ∂(ν n) ≤
              ∫ x, ψ m (g x) ∂(ν n) := by
            refine integral_mono hind_int hψ_int fun x => ?_
            by_cases hx : x ∈ S
            · have hcx : c ≤ g x := hx
              have hge : 1 ≤ (m + 1 : ℝ) * (g x - c) + 1 := by
                nlinarith [show (0 : ℝ) ≤ m by positivity, sub_nonneg.mpr hcx]
              rw [Set.indicator_of_mem hx, Pi.one_apply]
              dsimp [ψ]
              rw [max_eq_right (le_trans zero_le_one hge), min_eq_left hge]
            · rw [Set.indicator_of_notMem hx]
              exact hψ_nonneg m _
          rw [hind_val] at hmono
          linarith
        have hS_zero : ν n S = 0 := by
          rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hreal_zero
          exact hreal_zero.resolve_right (measure_ne_top _ _)
        rwa [ae_iff, hS_not_lt]
    simpa [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq] using
      hμ_iff.trans (forall_congr' hn_iff)
  have hS_meas : MeasurableSet[borel (Lp ℝ 2 μ)] { f : Lp ℝ 2 μ | ∀ᵐ x ∂μ, f x < c } := by
    rw [hset_eq]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m => ?_
    exact (isOpen_Iio.preimage (hF_cont n m)).measurableSet
  exact hU hS_meas

end OMA.P_mo_336283

open OMA.S_mo_336283 OMA.P_mo_336283 in
theorem OMA.solution : type_of% @OMA.S_mo_336283.main := by
  intro Ω X _ _ μ _ _ U hU
  exact ⟨part1 μ U hU, part2 μ U hU, part3 μ U hU⟩
