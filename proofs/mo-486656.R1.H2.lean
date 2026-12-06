import OMAReductions.R_mo_486656_R1
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology Convolution

namespace Mo486656Hadamard

noncomputable section

/-- Integrating a smooth parameter family over a fixed interval is smooth.
The parameter-dependent convolution theorem applies to the finite measure
on the interval once the smooth factor has compact support in its last variable. -/
private theorem smooth_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z => ∫ t in (0 : ℝ)..1, F (z, t)) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : ℝ → ℝ := fun _ => 1
  let g : E → ℝ → ℝ := fun z s => β s * F (z, -s)
  let C : E × ℝ → ℝ := fun p =>
    (f ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] g p.1) p.2
  have hcompact : IsCompact (closedBall (0 : ℝ) 2) := isCompact_closedBall _ _
  have hsupport : ∀ p s, p ∈ (univ : Set E) → s ∉ closedBall (0 : ℝ) 2 → g p s = 0 := by
    intro p s _ hs
    have hb : β s = 0 := by
      rw [← Function.notMem_support, β.support_eq]
      exact fun hb => hs (ball_subset_closedBall hb)
    simp [g, hb]
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hf : LocallyIntegrable f μ := (integrable_const (1 : ℝ)).locallyIntegrable
  have hg : ContDiffOn ℝ ∞ (Function.uncurry g) ((univ : Set E) ×ˢ (univ : Set ℝ)) := by
    apply ContDiff.contDiffOn
    change ContDiff ℝ ∞ (fun p : E × ℝ => β p.2 * F (p.1, -p.2))
    exact (β.contDiff.comp contDiff_snd).mul (hF.comp (by fun_prop))
  have hc₀ : ContDiffOn ℝ ∞ C ((univ : Set E) ×ˢ (univ : Set ℝ)) :=
    contDiffOn_convolution_right_with_param (ContinuousLinearMap.mul ℝ ℝ)
      isOpen_univ hcompact hsupport hf hg
  have hc : ContDiff ℝ ∞ C := contDiffOn_univ.mp (by simpa using hc₀)
  have heq (z : E) : C (z, 0) = ∫ t in (0 : ℝ)..1, F (z, t) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    unfold C convolution
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hβ : β (-t) = 1 := by
      apply β.one_of_mem_closedBall
      change dist (-t) 0 ≤ 1
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg ht.1.le]
      exact ht.2
    simp [f, g, hβ]
  simpa only [Function.comp_def, heq] using hc.comp (by fun_prop : ContDiff ℝ ∞
    (fun z : E => (z, (0 : ℝ))))

private theorem global_factor (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    ∃ h : ℝ × ℝ → ℝ, ContDiff ℝ ∞ h ∧
      ∀ z, g z - g (0, z.2) = z.1 * h z := by
  let d : ℝ × ℝ → ℝ := fun z => fderiv ℝ g z ((1, 0) : ℝ × ℝ)
  let h (z : ℝ × ℝ) := ∫ t in (0 : ℝ)..1, d (t * z.1, z.2)
  have hd : ContDiff ℝ ∞ d :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  refine ⟨h, smooth_average (fun w : (ℝ × ℝ) × ℝ => d (w.2 * w.1.1, w.1.2))
    (hd.comp (by fun_prop)), ?_⟩
  intro z
  have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ => g (s * z.1, z.2))
      (z.1 * d (t * z.1, z.2)) t := by
    have hp : HasDerivAt (fun s : ℝ => (s * z.1, z.2)) (z.1, 0) t := by
      simpa using ((hasDerivAt_id t).mul_const z.1).prodMk (hasDerivAt_const t z.2)
    have hc := (hg.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt.hasFDerivAt
      (x := (t * z.1, z.2))
    have he : (z.1, (0 : ℝ)) = z.1 • ((1, 0) : ℝ × ℝ) := by simp
    simpa only [he, ContinuousLinearMap.map_smul, smul_eq_mul, d, Function.comp_def] using
      hc.comp_hasDerivAt t hp
  have hcont : Continuous (fun t : ℝ => z.1 * d (t * z.1, z.2)) :=
    continuous_const.mul (hd.continuous.comp (by fun_prop))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ => hderiv t) (hcont.intervalIntegrable 0 1)
  simpa [h, intervalIntegral.integral_const_mul] using hFTC.symm

/-- Local division by the first coordinate on the plane. -/
theorem local_factor (g : ℝ × ℝ → ℝ)
    (hg : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ ∞ g z)
    (hzero : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), z.1 = 0 → g z = 0) :
    ∃ h : ℝ × ℝ → ℝ, (∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ ∞ h z) ∧
      ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), g z = z.1 * h z := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hg.and hzero)
  let β : ContDiffBump (0 : ℝ × ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let G (z : ℝ × ℝ) := β z * g z
  have hG : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball (0 : ℝ × ℝ) r
    · exact β.contDiffAt.mul (hball hz).1
    · have hz' : z ∈ (closedBall (0 : ℝ × ℝ) (r / 2))ᶜ := by
        intro hzz
        exact hz ((closedBall_subset_ball (by linarith : r / 2 < r)) hzz)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz'] with y hy
      have he : β y = 0 := by
        rw [← Function.notMem_support, β.support_eq]
        exact fun h => hy (ball_subset_closedBall h)
      simp [G, he]
  obtain ⟨h, hh, he⟩ := global_factor G hG
  refine ⟨h, Filter.Eventually.of_forall (fun _ => hh.contDiffAt), ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℝ × ℝ) (by positivity : 0 < r / 4)] with z hz
  have hz' : z ∈ closedBall (0 : ℝ × ℝ) (r / 4) := ball_subset_closedBall hz
  have haxis : ((0 : ℝ), z.2) ∈ ball (0 : ℝ × ℝ) r := by
    rw [mem_ball, Prod.dist_eq] at hz ⊢
    rw [Prod.snd_zero, Prod.fst_zero] at hz ⊢
    exact max_lt (by simpa using hr) (lt_trans ((le_max_right _ _).trans_lt hz) (by linarith))
  have hz0 : g (0, z.2) = 0 := (hball haxis).2 rfl
  simpa [G, β.one_of_mem_closedBall hz', hz0] using he z

end
end Mo486656Hadamard

open Filter OMA.S_mo_486656
open scoped Topology ContDiff

namespace MO486656Coordinates

noncomputable section

private theorem linear_coordinates (L : Plane →L[ℝ] ℝ) (hx : L (1, 0) ≠ 0) :
    ∃ e : Plane ≃L[ℝ] Plane, ∀ z, e z = (L z, z.2) := by
  let f := L.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hFormula (z : Plane) : L z = z.1 * L (1, 0) + z.2 * L (0, 1) := by
    have hz : z = z.1 • ((1, 0) : Plane) + z.2 • ((0, 1) : Plane) := by
      ext <;> simp
    calc
      L z = L (z.1 • (1, 0) + z.2 • (0, 1)) := congrArg L hz
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
  have hinj : Function.Injective f := by
    intro u v huv
    have hFirst : L u = L v := congrArg Prod.fst huv
    have hSecond' : (f u).2 = (f v).2 := congrArg Prod.snd huv
    have hSecond : u.2 = v.2 := hSecond'
    rw [hFormula u, hFormula v, hSecond, add_right_cancel_iff] at hFirst
    exact Prod.ext (mul_right_cancel₀ hx hFirst) hSecond
  have hsurj : Function.Surjective f := by
    intro z
    refine ⟨((z.1 - z.2 * L (0, 1)) / L (1, 0), z.2), Prod.ext ?_ rfl⟩
    change L ((z.1 - z.2 * L (0, 1)) / L (1, 0), z.2) = z.1
    rw [hFormula]
    simp [div_mul_cancel₀ _ hx]
  exact ⟨ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), fun _ => rfl⟩

private theorem smooth_dx {f : GermFun} (hf : smooth f) : smooth (dx f) := by
  filter_upwards [hf] with x hx
  exact (hx.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem smooth_dy {f : GermFun} (hf : smooth f) : smooth (dy f) := by
  filter_upwards [hf] with x hx
  exact (hx.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem straightening {a : GermFun} (ha : smooth a) (ha0 : a 0 = 0)
    (hax : dx a 0 ≠ 0) :
    ∃ e : OpenPartialHomeomorph Plane Plane,
      (∀ z, e z = (a z, z.2)) ∧ 0 ∈ e.source ∧ 0 ∈ e.target ∧ e.symm 0 = 0 ∧
      (∀ᶠ y in 𝓝 (0 : Plane), ContDiffAt ℝ ∞ e.symm y) := by
  let F : Plane → Plane := fun z => (a z, z.2)
  have f_zero : F 0 = 0 := by ext <;> simp [F, ha0]
  have hda0 : ContDiffAt ℝ ∞ a 0 := ha.self_of_nhds
  have smoothF {z : Plane} (hz : ContDiffAt ℝ ∞ a z) : ContDiffAt ℝ ∞ F z :=
    hz.prodMk contDiffAt_snd
  have fd {z : Plane} (hz : ContDiffAt ℝ ∞ a z) (e : Plane ≃L[ℝ] Plane)
      (he : ∀ w, e w = (fderiv ℝ a z w, w.2)) : HasFDerivAt F e.toContinuousLinearMap z := by
    have hh := (hz.differentiableAt (by simp)).hasFDerivAt.prodMk
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have he' : e.toContinuousLinearMap = (fderiv ℝ a z).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      apply ContinuousLinearMap.ext
      intro w
      exact he w
    rw [he']
    exact hh
  obtain ⟨linear, hlinear⟩ := linear_coordinates (fderiv ℝ a 0) hax
  let e := (smoothF hda0).toOpenPartialHomeomorph F (fd hda0 linear hlinear) (by simp)
  have hfirst (z : Plane) : e z = F z := rfl
  have hsrc : 0 ∈ e.source :=
    (smoothF hda0).mem_toOpenPartialHomeomorph_source (fd hda0 linear hlinear) (by simp)
  have htgt : 0 ∈ e.target := by
    simpa [hfirst, f_zero] using e.map_source hsrc
  have einv0 : e.symm 0 = 0 := by
    simpa [hfirst, f_zero] using e.left_inv hsrc
  have hReg : ∀ᶠ z in 𝓝 (0 : Plane), dx a z ≠ 0 := by
    have hcont := (smooth_dx ha).self_of_nhds.continuousAt
    exact hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hax)
  have hb := (e.continuousAt_symm htgt).tendsto
  rw [einv0] at hb
  have hnear := hb.eventually (ha.and hReg)
  refine ⟨e, hfirst, hsrc, htgt, einv0, ?_⟩
  filter_upwards [hnear, e.open_target.mem_nhds htgt] with y hy hyt
  obtain ⟨ly, hly⟩ := linear_coordinates (fderiv ℝ a (e.symm y)) hy.2
  exact e.contDiffAt_symm hyt (fd hy.1 ly hly) (smoothF hy.1)

def FlatDivision : Prop :=
  ∀ g : GermFun, smooth g → (∀ᶠ z in 𝓝 (0 : Plane), z.1 = 0 → g z = 0) →
    ∃ h : GermFun, smooth h ∧ ∀ᶠ z in 𝓝 (0 : Plane), g z = z.1 * h z

private theorem divide_x (flat : FlatDivision) {a b : GermFun} (ha : smooth a)
    (hb : smooth b) (ha0 : a 0 = 0) (hax : dx a 0 ≠ 0)
    (hzero : ∀ᶠ z in 𝓝 (0 : Plane), a z = 0 → b z = 0) :
    ∃ h : GermFun, smooth h ∧ ∀ᶠ z in 𝓝 (0 : Plane), b z = a z * h z := by
  obtain ⟨e, he, hes, het, e0, heInvSmooth⟩ := straightening ha ha0 hax
  have hInvT := (e.continuousAt_symm het).tendsto
  rw [e0] at hInvT
  have hForwardT : Tendsto e (𝓝 (0 : Plane)) (𝓝 0) := by
    have he0 : e 0 = 0 := by
      rw [he, ha0]
      rfl
    simpa only [he0] using (e.continuousAt hes).tendsto
  let g : GermFun := b ∘ e.symm
  have hg : smooth g := by
    filter_upwards [heInvSmooth, hInvT.eventually hb] with y hy hby
    exact hby.comp y hy
  have hg0 : ∀ᶠ y in 𝓝 (0 : Plane), y.1 = 0 → g y = 0 := by
    filter_upwards [e.open_target.mem_nhds het, hInvT.eventually hzero] with y hyt hy hy0
    apply hy
    have here : a (e.symm y) = y.1 := by
      simpa only [he, Prod.fst] using congrArg Prod.fst (e.right_inv hyt)
    exact here.trans hy0
  obtain ⟨h, hh, heq⟩ := flat g hg hg0
  refine ⟨h ∘ e, ?_, ?_⟩
  · filter_upwards [ha, hForwardT.eventually hh] with z haz hhz
    have hE : ContDiffAt ℝ ∞ e z := by
      have heq' : (e : Plane → Plane) = fun x => (a x, x.2) := funext he
      rw [heq']
      exact haz.prodMk contDiffAt_snd
    exact hhz.comp z hE
  · filter_upwards [e.open_source.mem_nhds hes, hForwardT.eventually heq] with z hzs hz
    change b (e.symm (e z)) = (e z).1 * h (e z) at hz
    rw [e.left_inv hzs] at hz
    simpa only [he, Prod.fst, Function.comp_apply] using hz

private theorem divide (flat : FlatDivision) {a b : GermFun} (ha : smooth a)
    (hb : smooth b) (ha0 : a 0 = 0) (htest : Tests a b) :
    ∃ h : GermFun, smooth h ∧ ∀ᶠ z in 𝓝 (0 : Plane), b z = a z * h z := by
  by_cases hax : dx a 0 = 0
  · have hay : dy a 0 ≠ 0 := by
      intro hay
      apply htest.1
      apply ContinuousLinearMap.ext
      intro z
      have hz : z = z.1 • ((1, 0) : Plane) + z.2 • ((0, 1) : Plane) := by
        ext <;> simp
      change fderiv ℝ a 0 z = 0
      calc
        fderiv ℝ a 0 z = fderiv ℝ a 0 (z.1 • (1, 0) + z.2 • (0, 1)) :=
          congrArg (fderiv ℝ a 0) hz
        _ = 0 := by
          unfold dx at hax
          unfold dy at hay
          simp only [map_add, map_smul, hax, hay, smul_zero, add_zero]
    let swap : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
    have hswap0 : swap 0 = 0 := map_zero _
    have hswap2 (z : Plane) : swap (swap z) = z := rfl
    have hswapT : Tendsto swap (𝓝 (0 : Plane)) (𝓝 0) := by
      simpa only [hswap0] using swap.continuous.continuousAt.tendsto (x := 0)
    have smooth_swap {f : GermFun} (hf : smooth f) : smooth (f ∘ swap) := by
      filter_upwards [hswapT.eventually hf] with z hz
      exact hz.comp z swap.contDiff.contDiffAt
    have hax' : dx (a ∘ swap) 0 ≠ 0 := by
      have hda : HasFDerivAt a (fderiv ℝ a (swap 0)) (swap 0) := by
        rw [hswap0]
        exact (ha.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      have hs : HasFDerivAt swap swap.toContinuousLinearMap 0 :=
        swap.toContinuousLinearMap.hasFDerivAt
      have h := hda.comp 0 hs
      rw [hswap0] at h
      rw [dx, h.fderiv]
      exact hay
    obtain ⟨h, hh, heq⟩ := divide_x flat (smooth_swap ha) (smooth_swap hb)
      (by simpa only [Function.comp_apply, hswap0] using ha0) hax'
      (hswapT.eventually htest.2)
    refine ⟨h ∘ swap, smooth_swap hh, ?_⟩
    filter_upwards [hswapT.eventually heq] with z hz
    simpa only [Function.comp_apply, hswap2] using hz
  · exact divide_x flat ha hb ha0 hax htest.2

theorem fromFlatDivision (flat : FlatDivision) : OMA.R_mo_486656_R1.H2 := by
  intro φ hφ hc
  obtain ⟨hAz, hBz, hA | hB⟩ := hc
  all_goals
    have hAs : smooth (A φ) := by
      filter_upwards [smooth_dx hφ] with x h
      exact h.neg
    have hBs : smooth (B φ) := by
      filter_upwards [smooth_dy hφ] with x h
      exact contDiffAt_fst.sub h
    have hOne : smooth (fun _ => (1 : ℝ)) := Eventually.of_forall fun _ => contDiffAt_const
  · obtain ⟨h, hh, he⟩ := divide flat hAs hBs hAz hA
    exact ⟨A φ, fun _ => 1, h, hAs, hOne, hh, hAz, Or.inl one_ne_zero,
      he.mono (fun _ hz => ⟨(mul_one _).symm, hz⟩)⟩
  · obtain ⟨h, hh, he⟩ := divide flat hBs hAs hBz hB
    exact ⟨B φ, h, fun _ => 1, hBs, hh, hOne, hBz, Or.inr one_ne_zero,
      he.mono (fun _ hz => ⟨hz, (mul_one _).symm⟩)⟩

end

end MO486656Coordinates

theorem OMA.solution : OMA.R_mo_486656_R1.H2 :=
  MO486656Coordinates.fromFlatDivision Mo486656Hadamard.local_factor
