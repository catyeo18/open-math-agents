import OMAStatements.S_mo_258539
import Mathlib

/-!
Homogeneity makes `‖K (c i r)‖` constant, so differentiating `⟪K (c i r), K (c i r)⟫` gives
`⟪K (c i r), V i r⟫ = 0` for every `r`. Differentiating this identically zero function at `0`
gives `⟪V i 0, V i 0⟫ + ⟪K x, A i⟫ = 0`. Writing the `L²` inner products as integrals and
summing over `i` gives the formula.
-/

theorem OMA.solution : type_of% @OMA.S_mo_258539.main := by
  intro M _ μ K hhom x n c hc V A hKd hVd
  have hnorm : ∀ b, ‖K b‖ = ‖K x‖ := by
    intro b
    obtain ⟨s, hs, hK⟩ := hhom x b
    rw [hK, MeasureTheory.Lp.norm_compMeasurePreserving]
  have horth : ∀ i r, inner ℝ (K (c i r)) (V i r) = 0 := by
    intro i r
    have hfun : (fun t => inner ℝ (K (c i t)) (K (c i t))) = fun _ => ‖K x‖ ^ 2 := by
      funext t
      rw [real_inner_self_eq_norm_sq, hnorm]
    have hd : HasDerivAt (fun t => inner ℝ (K (c i t)) (K (c i t)))
        (inner ℝ (K (c i r)) (V i r) + inner ℝ (V i r) (K (c i r))) r :=
      (hKd i r).inner ℝ (hKd i r)
    rw [hfun] at hd
    have := hd.unique (hasDerivAt_const r _)
    rw [real_inner_comm (K (c i r)) (V i r)] at this
    linarith
  have hzero : ∀ i, inner ℝ (V i 0) (V i 0) + inner ℝ (K x) (A i) = 0 := by
    intro i
    have hd : HasDerivAt (fun t => inner ℝ (K (c i t)) (V i t))
        (inner ℝ (K (c i 0)) (A i) + inner ℝ (V i 0) (V i 0)) 0 :=
      (hKd i 0).inner ℝ (hVd i)
    have hfun : (fun t => inner ℝ (K (c i t)) (V i t)) = fun _ => (0 : ℝ) := funext (horth i)
    rw [hfun] at hd
    have := hd.unique (hasDerivAt_const 0 (0 : ℝ))
    rw [hc i] at this
    linarith
  have hfL : ∀ i, (fun y => inner ℝ (V i 0 y) (V i 0 y)) = fun y => (V i 0 y) ^ 2 := by
    intro i
    funext y
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hfR : ∀ i, (fun y => inner ℝ (K x y) (A i y)) = fun y => K x y * A i y := by
    intro i
    funext y
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hL : ∀ i, inner ℝ (V i 0) (V i 0) = ∫ y, (V i 0 y) ^ 2 ∂μ := by
    intro i
    rw [MeasureTheory.L2.inner_def]
    exact congrArg (fun g => ∫ y, g y ∂μ) (hfL i)
  have hR : ∀ i, inner ℝ (K x) (A i) = ∫ y, K x y * A i y ∂μ := by
    intro i
    rw [MeasureTheory.L2.inner_def]
    exact congrArg (fun g => ∫ y, g y ∂μ) (hfR i)
  have intL : ∀ i, MeasureTheory.Integrable (fun y => (V i 0 y) ^ 2) μ := by
    intro i
    rw [← hfL i]
    exact MeasureTheory.L2.integrable_inner _ _
  have intR : ∀ i, MeasureTheory.Integrable (fun y => K x y * A i y) μ := by
    intro i
    rw [← hfR i]
    exact MeasureTheory.L2.integrable_inner _ _
  have hrhs : ∫ y, K x y * (-(∑ i, A i y)) ∂μ = -∑ i, ∫ y, K x y * A i y ∂μ := by
    rw [← MeasureTheory.integral_finsetSum _ (fun i _ => intR i), ← MeasureTheory.integral_neg]
    congr 1
    funext y
    rw [mul_neg, Finset.mul_sum]
  rw [hrhs, MeasureTheory.integral_finsetSum _ (fun i _ => intL i), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hL i, ← hR i]
  linarith [hzero i]
