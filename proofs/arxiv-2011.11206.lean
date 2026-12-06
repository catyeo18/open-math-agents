import OMAStatements.S_arxiv_2011_11206
import Mathlib

namespace OMA.P_arxiv_2011_11206

open Filter Set
open scoped Topology
open OMA.S_arxiv_2011_11206

/-- The dilation as a continuous real-linear map. -/
noncomputable def dilL (p : ℕ × ℕ) (t : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  ((t ^ p.1) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod ((t ^ p.2) • ContinuousLinearMap.snd ℝ ℂ ℂ)

lemma dilL_apply (p : ℕ × ℕ) (t : ℝ) (z : ℂ × ℂ) : dilL p t z = dilate p t z := by
  simp [dilL, dilate]

lemma dilate_surj (p : ℕ × ℕ) (t : ℝ) (ht : t ≠ 0) (u : ℂ × ℂ) :
    ∃ x, dilate p t x = u := by
  refine ⟨((t ^ p.1)⁻¹ • u.1, (t ^ p.2)⁻¹ • u.2), ?_⟩
  have h1 : t ^ p.1 ≠ 0 := pow_ne_zero _ ht
  have h2 : t ^ p.2 ≠ 0 := pow_ne_zero _ ht
  refine Prod.ext ?_ ?_
  · show t ^ p.1 • ((t ^ p.1)⁻¹ • u.1) = u.1
    rw [smul_smul, mul_inv_cancel₀ h1, one_smul]
  · show t ^ p.2 • ((t ^ p.2)⁻¹ • u.2) = u.2
    rw [smul_smul, mul_inv_cancel₀ h2, one_smul]

lemma critical_dilate (f : ℂ × ℂ → ℂ) (p : ℕ × ℕ) (d : ℕ) (hf : Differentiable ℝ f)
    (hhom : ∀ t : ℝ, 0 < t → ∀ z, f (dilate p t z) = t ^ d • f z)
    (t : ℝ) (ht : 0 < t) (z : ℂ × ℂ) (hz : Critical f z) : Critical f (dilate p t z) := by
  intro hL
  apply hz
  have hfun : f ∘ (dilL p t) = fun y => t ^ d • f y := by
    funext y
    simp [Function.comp, dilL_apply, hhom t ht]
  have heq : (fderiv ℝ f (dilL p t z)).comp (dilL p t) = t ^ d • fderiv ℝ f z := by
    have hc := fderiv_comp z (hf (dilL p t z)) (dilL p t).differentiableAt
    rw [ContinuousLinearMap.fderiv, hfun, fderiv_fun_const_smul (hf z)] at hc
    exact hc.symm
  have htd : t ^ d ≠ 0 := pow_ne_zero _ ht.ne'
  intro y
  obtain ⟨u, hu⟩ := hL (t ^ d • y)
  obtain ⟨x, hx⟩ := dilate_surj p t ht.ne' u
  refine ⟨x, ?_⟩
  have h := congrArg (fun L => L x) heq
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    dilL_apply] at h
  rw [hx, hu] at h
  exact (smul_right_injective ℂ htd h).symm

lemma good_all (f : ℂ × ℂ → ℂ) (p : ℕ × ℕ) (d : ℕ) (hf : Differentiable ℝ f)
    (hp1 : 0 < p.1) (hp2 : 0 < p.2)
    (hhom : ∀ t : ℝ, 0 < t → ∀ z, f (dilate p t z) = t ^ d • f z)
    (hgood : GoodWeight f p) (q : ℕ × ℕ) : GoodWeight f q := by
  intro γ a b _ _ hcrit ha hb
  by_contra hab
  push Not at hab
  obtain ⟨ha0, hb0⟩ := hab
  have e1 := ha.eventually_ne ha0
  have e2 := hb.eventually_ne hb0
  obtain ⟨t0, hc, h1, h2⟩ := (hcrit.and (e1.and e2)).exists
  have z1 : (γ t0).1 ≠ 0 := by
    intro h; apply h1; simp [h]
  have z2 : (γ t0).2 ≠ 0 := by
    intro h; apply h2; simp [h]
  set z := γ t0 with hzdef
  have key := hgood (fun τ => dilate p τ z) z.1 z.2 ?_ ?_ ?_ ?_ ?_
  · rcases key with h | h
    · exact z1 h
    · exact z2 h
  · show AnalyticAt ℝ (fun τ : ℝ => ((τ ^ p.1) • z.1, (τ ^ p.2) • z.2)) 0
    exact ((analyticAt_id.pow p.1).smul analyticAt_const).prod
      ((analyticAt_id.pow p.2).smul analyticAt_const)
  · simp [dilate, zero_pow hp1.ne', zero_pow hp2.ne']
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact critical_dilate f p d hf hhom τ hτ z hc
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have : (τ ^ p.1) ≠ 0 := pow_ne_zero _ (ne_of_gt hτ)
    show z.1 = (τ ^ p.1)⁻¹ • (τ ^ p.1 • z.1)
    rw [smul_smul, inv_mul_cancel₀ this, one_smul]
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have : (τ ^ p.2) ≠ 0 := pow_ne_zero _ (ne_of_gt hτ)
    show z.2 = (τ ^ p.2)⁻¹ • (τ ^ p.2 • z.2)
    rw [smul_smul, inv_mul_cancel₀ this, one_smul]

theorem solution_main : type_of% @OMA.S_arxiv_2011_11206.main := by
  intro f p d hf hp1 hp2 hhom
  constructor
  · intro hgood q _ _
    exact good_all f p d hf hp1 hp2 hhom hgood q
  · intro h
    exact h p hp1 hp2

end OMA.P_arxiv_2011_11206

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11206.main :=
  OMA.P_arxiv_2011_11206.solution_main
