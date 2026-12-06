import OMAReductions.R_InvariantSubspaceProblem_Invariant_subspace_problem_R3
import Mathlib

/-!
If a nonzero bounded operator `S` commutes with `T`, then `ker S` and the closure of `range S`
are closed `T`-invariant subspaces. When `S` is not injective the kernel is nontrivial; when the
range of `S` is not dense its closure is nontrivial.
-/

open InvariantSubspaceProblem

theorem OMA.solution : OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R3.H1 := by
  intro H _ _ T S hS hcomm hcase
  rcases hcase with hinj | hdense
  · refine ⟨⟨LinearMap.ker (S : H →ₗ[ℂ] H), ?_, ?_, ?_, ?_⟩⟩
    · intro h
      exact hinj (LinearMap.ker_eq_bot.mp h)
    · intro h
      apply hS
      ext x
      have hx : x ∈ LinearMap.ker (S : H →ₗ[ℂ] H) := h ▸ Submodule.mem_top
      simpa using hx
    · exact S.isClosed_ker
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : S x = 0 := hx
      show S (T x) = 0
      rw [hcomm, hx', map_zero]
  · refine ⟨⟨(LinearMap.range (S : H →ₗ[ℂ] H)).topologicalClosure, ?_, ?_, ?_, ?_⟩⟩
    · intro h
      apply hS
      ext x
      have hx : S x ∈ (LinearMap.range (S : H →ₗ[ℂ] H)).topologicalClosure :=
        Submodule.le_topologicalClosure _ ⟨x, rfl⟩
      rw [h, Submodule.mem_bot] at hx
      simpa using hx
    · intro h
      apply hdense
      have h2 := congrArg (fun W : Submodule ℂ H => (W : Set H)) h
      simp only [Submodule.topologicalClosure_coe, Submodule.top_coe, LinearMap.coe_range,
        ContinuousLinearMap.coe_coe] at h2
      exact dense_iff_closure_eq.mpr h2
    · exact Submodule.isClosed_topologicalClosure _
    · rintro _ ⟨y, hy, rfl⟩
      rw [Submodule.topologicalClosure_coe] at hy
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      refine map_mem_closure T.continuous hy ?_
      rintro z ⟨w, rfl⟩
      refine ⟨T w, ?_⟩
      simp only [ContinuousLinearMap.coe_coe]
      exact hcomm w
