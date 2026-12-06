import OMAStatements.S_mo_289154
import Mathlib

open OMA.S_mo_289154 Bornology in
theorem OMA.solution : type_of% @OMA.S_mo_289154.main := by
  intro 𝕜 _ E _ _ _ _ _ _ _ _ _
  constructor
  · intro h F _ _ f hf
    have hcont : ∀ φ : StrongDual 𝕜 F, Continuous (fun x => φ (f x)) := by
      intro φ
      have := h ((φ : F →ₗ[𝕜] 𝕜) ∘ₗ f) (fun s hs => by
        have h1 := (hf s hs).image φ
        rw [← Set.image_comp] at h1
        exact h1)
      exact this
    have hset : {p : E × F | f p.1 = p.2} = ⋂ φ : StrongDual 𝕜 F, {p : E × F | φ (f p.1) = φ p.2} := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      exact SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)
    rw [hset]
    exact isClosed_iInter fun φ =>
      isClosed_eq ((hcont φ).comp continuous_fst) (φ.continuous.comp continuous_snd)
  · intro h f hf
    have hg := h 𝕜 f hf
    apply LinearMap.continuous_of_isClosed_ker
    have : (LinearMap.ker f : Set E) = (fun x : E => ((x, (0 : 𝕜)) : E × 𝕜)) ⁻¹' {p : E × 𝕜 | f p.1 = p.2} := by
      ext x
      simp
    rw [this]
    exact hg.preimage (by fun_prop)
