import OMAStatements.S_mo_272806
open MeasureTheory ProbabilityTheory unitInterval in
theorem OMA.solution : type_of% @OMA.S_mo_272806.main := by
  intro V _ H p
  classical
  have hm : Measurable (fun E : Set (Sym2 V) => SimpleGraph.fromEdgeSet (E ∪ H.edgeSet)) := by
    refine SimpleGraph.measurable_fromEdgeSet.comp ?_
    exact measurable_set_iff.2 (fun e => by
      have h1 : Measurable fun E : Set (Sym2 V) => e ∈ E := measurable_set_iff.1 measurable_id e
      exact h1.or measurable_const)
  have hd : Measurable (fun G : SimpleGraph V => G.edgeSet \ H.edgeSet) := by
    refine measurable_set_iff.2 (fun e => ?_)
    have h1 : Measurable fun E : Set (Sym2 V) => e ∈ E := measurable_set_iff.1 measurable_id e
    exact (h1.comp SimpleGraph.measurable_edgeSet).and measurable_const
  have hs : MeasurableSet {G : SimpleGraph V | H ≤ G} := by
    have : {G : SimpleGraph V | H ≤ G} = {G | ∀ u v, H.Adj u v → G.Adj u v} := by
      ext G; simp [SimpleGraph.le_iff_adj]
    rw [this]
    refine measurableSet_setOf.2 (Measurable.forall fun u => Measurable.forall fun v => ?_)
    exact Measurable.imp measurable_const
      ((measurable_pi_apply v).comp ((measurable_pi_apply u).comp SimpleGraph.measurable_adj))
  refine ⟨(setBernoulli (Sym2.diagSetᶜ \ H.edgeSet) p).map
    (fun E : Set (Sym2 V) => SimpleGraph.fromEdgeSet (E ∪ H.edgeSet)), ?_, ?_, ?_⟩
  · exact Measure.isProbabilityMeasure_map hm.aemeasurable
  · rw [ae_map_iff hm.aemeasurable hs]
    refine ae_of_all _ (fun E => ?_)
    intro u v huv
    simp [SimpleGraph.fromEdgeSet_adj, huv.ne]
    exact Or.inr huv
  · rw [Measure.map_map hd hm]
    have : (fun G : SimpleGraph V => G.edgeSet \ H.edgeSet) ∘
        (fun E : Set (Sym2 V) => SimpleGraph.fromEdgeSet (E ∪ H.edgeSet))
        =ᵐ[setBernoulli (Sym2.diagSetᶜ \ H.edgeSet) p] id := by
      filter_upwards [setBernoulli_ae_subset] with E hE
      ext e
      have := @hE e
      simp only [Function.comp, SimpleGraph.edgeSet_fromEdgeSet, id, Set.mem_diff, Set.mem_union,
        Set.mem_compl_iff, Sym2.mem_diagSet] at this ⊢
      tauto
    rw [Measure.map_congr this, Measure.map_id]
