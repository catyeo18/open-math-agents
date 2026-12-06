import OMAStatements.S_arxiv_1810_08483

namespace OMA.S_arxiv_1810_08483

lemma compact_test_exists_outside {m : ℕ} (hm : 0 < m) {φ : Space m → ℝ}
    (hc : HasCompactSupport φ) : ∃ z, z ∉ tsupport φ := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space m)).mp hc.isCompact.isBounded
  let i : Fin m ⊕ Fin m := Sum.inl ⟨0, hm⟩
  refine ⟨EuclideanSpace.single i (|R| + 1), fun hz => ?_⟩
  have hn := Metric.mem_closedBall.mp (hR hz)
  rw [dist_zero_right, EuclideanSpace.norm_single, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ |R| + 1)] at hn
  linarith [le_abs_self R]

end OMA.S_arxiv_1810_08483

namespace OMA.S_arxiv_1810_08483

lemma analytic_compact_test_zero {m : ℕ} (hm : 0 < m) {φ : Space m → ℝ}
    (ha : ContDiff ℝ ⊤ φ) (hc : HasCompactSupport φ) : φ = 0 := by
  obtain ⟨z, hz⟩ := compact_test_exists_outside hm hc
  have han : AnalyticOnNhd ℝ φ Set.univ := ha.analyticOnNhd
  have hev : φ =ᶠ[nhds z] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hz
  have hzero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ z) hev
  funext x
  simpa using hzero (Set.mem_univ x)

end OMA.S_arxiv_1810_08483

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_08483.main := by
  intro m hm s hs hs1 f hf u hu hbounded hsaddle heq φ hφ hc
  have hm0 : 0 < m := by omega
  obtain rfl := OMA.S_arxiv_1810_08483.analytic_compact_test_zero hm0 hφ hc
  simp [OMA.S_arxiv_1810_08483.energy]
