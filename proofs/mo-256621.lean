import OMAStatements.S_mo_256621
import Mathlib

/-!
Take T x = x e with e = (1,0), a unit vector. Then T* T = id. In finite dimension every graph
is closed, so every operator is closed and equals its closure. The identity on the whole line
is self-adjoint. The operator T T* on the domain range T is closed with domain the line spanned
by e, which is not dense in the plane, so it is not self-adjoint.
-/

theorem OMA.solution : type_of% @OMA.S_mo_256621.main := by
  have key : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (f : E →ₗ.[ℝ] E), f.closure = f := by
    intro E _ _ _ f
    have hc : f.IsClosed := Submodule.closed_of_finiteDimensional f.graph
    exact LinearPMap.eq_of_eq_graph
      (hc.isClosable.graph_closure_eq_closure_graph.symm.trans
        (_root_.IsClosed.submodule_topologicalClosure_eq hc))
  obtain ⟨e, he⟩ : ∃ e : OMA.S_mo_256621.Target, e = WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) :=
    ⟨_, rfl⟩
  have h2 : (ContinuousLinearMap.toSpanSingleton ℝ e).adjoint.comp
      (ContinuousLinearMap.toSpanSingleton ℝ e) = ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.ext_ring ?_
    simp [ContinuousLinearMap.adjoint_toSpanSingleton, he]
  refine ⟨ContinuousLinearMap.toSpanSingleton ℝ e, ?_, h2, ?_, ?_⟩
  · intro x y h
    have h' := congrArg (ContinuousLinearMap.toSpanSingleton ℝ e).adjoint h
    change ((ContinuousLinearMap.toSpanSingleton ℝ e).adjoint.comp
      (ContinuousLinearMap.toSpanSingleton ℝ e)) x = ((ContinuousLinearMap.toSpanSingleton ℝ e).adjoint.comp
      (ContinuousLinearMap.toSpanSingleton ℝ e)) y at h'
    rw [h2] at h'
    exact h'
  · rw [h2]
    refine ⟨LinearPMap.IsClosed.isClosable (Submodule.closed_of_finiteDimensional _), ?_⟩
    rw [key ℝ, LinearPMap.isSelfAdjoint_def,
      ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense _
        (by rw [Submodule.top_coe]; exact dense_univ),
      ContinuousLinearMap.adjoint_id]
  · rintro ⟨_, hsa⟩
    rw [key OMA.S_mo_256621.Target] at hsa
    have hd : Dense ((LinearMap.range
        (ContinuousLinearMap.toSpanSingleton ℝ e : ℝ →ₗ[ℝ] OMA.S_mo_256621.Target)) :
        Set OMA.S_mo_256621.Target) := hsa.dense_domain
    have hcl : IsClosed ((LinearMap.range
        (ContinuousLinearMap.toSpanSingleton ℝ e : ℝ →ₗ[ℝ] OMA.S_mo_256621.Target)) :
        Set OMA.S_mo_256621.Target) := Submodule.closed_of_finiteDimensional _
    have h3 := hd.closure_eq
    rw [hcl.closure_eq] at h3
    have hm : (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) : OMA.S_mo_256621.Target) ∈ ((LinearMap.range
        (ContinuousLinearMap.toSpanSingleton ℝ e : ℝ →ₗ[ℝ] OMA.S_mo_256621.Target)) :
        Set OMA.S_mo_256621.Target) := by
      rw [h3]
      exact Set.mem_univ _
    obtain ⟨x, hx⟩ := LinearMap.mem_range.1 hm
    have h1 := congrArg (fun v : OMA.S_mo_256621.Target => (WithLp.ofLp v).2) hx
    simp [he] at h1
