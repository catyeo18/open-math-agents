import OMAStatements.S_mo_405514
import Mathlib

/-!
The statement is false. Take K = closedBall 0 2, p = 1, v = 1 and e the squaring map on
{Re z > 0} (built as log, then multiplication by 2, then exp), with inverse w ↦ exp (log w / 2).
Near (0,1) we get Φ(t,z)^2 = z^2 + t, and by the identity theorem this holds on the connected set
ball 0 ε × ball 0 2. At z = 0 this gives Φ(t,0)^2 = t for small t, while Φ(0,0) = 0; the derivative
at t = 0 of Φ(t,0)^2 is then 0, not 1.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405514.main) := by
  intro H
  obtain ⟨e, he⟩ : ∃ e : OpenPartialHomeomorph ℂ ℂ, e = Complex.expOpenPartialHomeomorph.symm.trans
      ((Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).toOpenPartialHomeomorph.trans
        Complex.expOpenPartialHomeomorph) := ⟨_, rfl⟩
  have he_app : ∀ z, e z = Complex.exp (2 * Complex.log z) := by
    intro z
    rw [he]
    rfl
  have he_symm : ∀ w, e.symm w = Complex.exp (2⁻¹ * Complex.log w) := by
    intro w
    rw [he]
    rfl
  have h1src : (1 : ℂ) ∈ e.source := by
    rw [he]
    simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨Complex.one_mem_slitPlane, Set.mem_univ _, ?_⟩
    show (2 * Complex.log 1).im ∈ Set.Ioo (-Real.pi) Real.pi
    rw [Complex.log_one, mul_zero, Complex.zero_im]
    exact ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  have he1 : e 1 = 1 := by rw [he_app, Complex.log_one, mul_zero, Complex.exp_zero]
  have he0 : e 0 = 1 := by rw [he_app, Complex.log_zero, mul_zero, Complex.exp_zero]
  have hsq : ∀ x ∈ e.source, e x = x ^ 2 := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact zero_ne_one (e.injOn hx h1src (he0.trans he1.symm))
    rw [he_app, show (2 : ℂ) * Complex.log x = Complex.log x + Complex.log x by ring,
      Complex.exp_add, Complex.exp_log hx0, sq]
  have hF : AnalyticAt ℂ (fun z => e z) 1 := by
    have h : (fun z => e z) = fun z => Complex.exp (2 * Complex.log z) := funext he_app
    rw [h]
    exact (analyticAt_const.mul (analyticAt_clog Complex.one_mem_slitPlane)).cexp'
  have hI : AnalyticAt ℂ (fun w => e.symm w) (e 1) := by
    have h : (fun w => e.symm w) = fun w => Complex.exp (2⁻¹ * Complex.log w) := funext he_symm
    rw [h, he1]
    exact (analyticAt_const.mul (analyticAt_clog Complex.one_mem_slitPlane)).cexp'
  obtain ⟨U, ε, Φ, -, hKU, hε, hΦ, hΦ0, hΦe⟩ :=
    H (Metric.closedBall 0 2) (isCompact_closedBall 0 2) 1
      (by rw [Metric.mem_closedBall, dist_zero_right, norm_one]; norm_num) e h1src hF hI 1
  have h0U : (0 : ℂ) ∈ U := hKU (Metric.mem_closedBall_self (by norm_num))
  have hb2 : Metric.ball (0 : ℂ) 2 ⊆ U := Metric.ball_subset_closedBall.trans hKU
  have hSsub : Metric.ball (0 : ℂ) ε ×ˢ Metric.ball (0 : ℂ) 2 ⊆ Metric.ball 0 ε ×ˢ U :=
    Set.prod_mono subset_rfl hb2
  have hconn : IsPreconnected (Metric.ball (0 : ℂ) ε ×ˢ Metric.ball (0 : ℂ) 2) :=
    ((convex_ball (0 : ℂ) ε).prod (convex_ball (0 : ℂ) 2)).isPreconnected
  have h01 : ((0 : ℂ), (1 : ℂ)) ∈ Metric.ball (0 : ℂ) ε ×ˢ Metric.ball (0 : ℂ) 2 := by
    refine ⟨Metric.mem_ball_self hε, ?_⟩
    show (1 : ℂ) ∈ Metric.ball 0 2
    rw [Metric.mem_ball, dist_zero_right, norm_one]
    norm_num
  have hFan : AnalyticOnNhd ℂ (fun tz : ℂ × ℂ => Φ tz ^ 2 - (tz.2 ^ 2 + tz.1))
      (Metric.ball (0 : ℂ) ε ×ˢ Metric.ball (0 : ℂ) 2) :=
    fun x hx => ((hΦ x (hSsub hx)).pow 2).sub ((analyticAt_snd.pow 2).add analyticAt_fst)
  have hc : ContinuousAt (fun tz : ℂ × ℂ => e tz.2 + tz.1 * 1) ((0 : ℂ), (1 : ℂ)) :=
    ((ContinuousAt.comp (g := e) (f := Prod.snd) (x := ((0 : ℂ), (1 : ℂ)))
      (e.continuousAt h1src) continuousAt_snd)).add (continuousAt_fst.mul continuousAt_const)
  have hFev : (fun tz : ℂ × ℂ => Φ tz ^ 2 - (tz.2 ^ 2 + tz.1)) =ᶠ[nhds ((0 : ℂ), (1 : ℂ))] 0 := by
    have hmem : ∀ᶠ tz in nhds ((0 : ℂ), (1 : ℂ)), e tz.2 + tz.1 * 1 ∈ e.target :=
      hc.preimage_mem_nhds (e.open_target.mem_nhds (by
        show e 1 + 0 * 1 ∈ e.target
        rw [zero_mul, add_zero]
        exact e.map_source h1src))
    have hz : ∀ᶠ tz in nhds ((0 : ℂ), (1 : ℂ)), tz.2 ∈ e.source :=
      continuousAt_snd.preimage_mem_nhds (e.open_source.mem_nhds h1src)
    filter_upwards [hΦe, hmem, hz] with tz h1 h2 h3
    have h1' : Φ tz = e.symm (e tz.2 + tz.1 * 1) := h1
    have key : Φ tz ^ 2 = e tz.2 + tz.1 * 1 := by
      rw [h1', ← hsq _ (e.map_target h2), e.right_inv h2]
    show Φ tz ^ 2 - (tz.2 ^ 2 + tz.1) = 0
    rw [key, hsq _ h3]
    ring
  have hEq := hFan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn h01 hFev
  have h00 : ((0 : ℂ), (0 : ℂ)) ∈ Metric.ball (0 : ℂ) ε ×ˢ U := ⟨Metric.mem_ball_self hε, h0U⟩
  have hg : AnalyticAt ℂ (fun t : ℂ => Φ (t, 0)) 0 :=
    AnalyticAt.comp (g := Φ) (f := fun t : ℂ => (t, (0 : ℂ))) (x := (0 : ℂ)) (hΦ _ h00)
      (analyticAt_id.prod analyticAt_const)
  have hd := hg.differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun t : ℂ => Φ (t, 0) * Φ (t, 0)) 1 0 := by
    refine (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with t ht
    have hm : ((t, (0 : ℂ)) : ℂ × ℂ) ∈ Metric.ball (0 : ℂ) ε ×ˢ Metric.ball (0 : ℂ) 2 :=
      ⟨ht, Metric.mem_ball_self (by norm_num)⟩
    have h' : Φ (t, 0) ^ 2 - ((0 : ℂ) ^ 2 + t) = 0 := hEq hm
    show Φ (t, 0) * Φ (t, 0) = t
    linear_combination h'
  have h3 := (hd.mul hd).unique h2
  rw [hΦ0 0 h0U, mul_zero, zero_mul, add_zero] at h3
  exact zero_ne_one h3
