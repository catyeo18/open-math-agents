import OMAStatements.S_mo_250396
import Mathlib

theorem eps_ne_zero250396 : (DualNumber.eps : DualNumber ℚ) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  simp at this

theorem inj250396 : Module.Injective (DualNumber ℚ) (DualNumber ℚ) := by
  apply Module.Baer.injective
  intro I g
  rcases DualNumber.ideal_trichotomy I with rfl | rfl | rfl
  · refine ⟨0, fun x hx => ?_⟩
    have hx0 : x = 0 := (Submodule.mem_bot _).mp hx
    subst hx0
    show (0 : DualNumber ℚ) = g 0
    exact (map_zero g).symm
  · set x := g ⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ with hxdef
    have hεx : DualNumber.eps * x = 0 := by
      have e : (DualNumber.eps : DualNumber ℚ) • (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ :
          Ideal.span {(DualNumber.eps : DualNumber ℚ)}) = 0 := by
        ext1
        simp [DualNumber.eps_mul_eps]
      have := congrArg g e
      rw [map_smul, map_zero] at this
      exact this
    have hxfst : x.fst = 0 := by
      have := congrArg TrivSqZeroExt.snd hεx
      simpa using this
    let c : DualNumber ℚ := TrivSqZeroExt.inl x.snd
    have hc : DualNumber.eps * c = x := by
      ext <;> simp [c, hxfst]
    refine ⟨LinearMap.toSpanSingleton (DualNumber ℚ) (DualNumber ℚ) c, fun y hy => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    have e2 : (⟨a * DualNumber.eps, hy⟩ : Ideal.span {(DualNumber.eps : DualNumber ℚ)}) =
        a • ⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ := by
      ext1; simp
    rw [e2, map_smul, ← hxdef, ← hc]
    simp [mul_assoc]
  · refine ⟨g ∘ₗ (LinearEquiv.ofTop (⊤ : Ideal (DualNumber ℚ)) rfl).symm.toLinearMap,
      fun x hx => ?_⟩
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    congr 1

theorem notss250396 : ¬ IsSemisimpleRing (DualNumber ℚ) := by
  intro h
  have := h
  obtain ⟨J, hJ⟩ := exists_isCompl (IsLocalRing.maximalIdeal (DualNumber ℚ))
  have hm := DualNumber.maximalIdeal_eq_span_singleton_eps (K := ℚ)
  have hne : IsLocalRing.maximalIdeal (DualNumber ℚ) ≠ ⊥ := by
    rw [hm]
    intro hb
    apply eps_ne_zero250396
    have : (DualNumber.eps : DualNumber ℚ) ∈ Ideal.span {(DualNumber.eps : DualNumber ℚ)} :=
      Ideal.mem_span_singleton_self _
    rw [hb] at this
    exact (Submodule.mem_bot _).mp this
  rcases DualNumber.ideal_trichotomy J with rfl | rfl | rfl
  · have := hJ.sup_eq_top
    rw [sup_bot_eq] at this
    exact (IsLocalRing.maximalIdeal.isMaximal (DualNumber ℚ)).ne_top this
  · have := hJ.inf_eq_bot
    rw [← hm, inf_idem] at this
    exact hne this
  · have := hJ.inf_eq_bot
    rw [inf_top_eq] at this
    exact hne this

theorem OMA.solution : type_of% @OMA.S_mo_250396.main := by
  letI : Algebra (DualNumber ℚ) ℚ := TrivSqZeroExt.algebraBase ℚ ℚ
  have hsurj : Function.Surjective (Algebra.linearMap (DualNumber ℚ) ℚ) := by
    intro q
    exact ⟨TrivSqZeroExt.inl q, rfl⟩
  refine ⟨inferInstance, inferInstanceAs (FiniteDimensional ℚ (ℚ × ℚ)), inj250396,
    notss250396, ?_, ?_, ?_, ?_⟩
  · exact Module.Finite.of_surjective _ hsurj
  · intro hP
    obtain ⟨s, hs⟩ := Module.projective_lifting_property
      (Algebra.linearMap (DualNumber ℚ) ℚ) LinearMap.id hsurj
    have h1 : (s 1).fst = 1 := by
      have := LinearMap.congr_fun hs 1
      exact this
    have h2 : (DualNumber.eps : DualNumber ℚ) • (1 : ℚ) = 0 := by
      show (DualNumber.eps : DualNumber ℚ).fst * 1 = 0
      simp
    have h3 : DualNumber.eps * s 1 = 0 := by
      have := congrArg s h2
      rw [map_smul, map_zero] at this
      exact this
    have := congrArg TrivSqZeroExt.snd h3
    simp [h1] at this
  · let D0 : DualNumber ℚ →ₗ[ℚ] DualNumber ℚ :=
      TrivSqZeroExt.inrHom ℚ ℚ ∘ₗ TrivSqZeroExt.sndHom ℚ ℚ
    let D : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ) := Derivation.mk' D0 (by
      intro a b
      ext <;> simp [D0] <;> ring)
    refine ⟨D, fun hD => ?_⟩
    have := congrArg (fun d : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ) => (d DualNumber.eps).snd) hD
    simp [D, D0] at this
  · intro d a
    have hrep : a = algebraMap ℚ (DualNumber ℚ) a.fst + a.snd • DualNumber.eps := by
      ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
    have hdε : (d DualNumber.eps).fst = 0 := by
      have h0 : d (DualNumber.eps * DualNumber.eps) = 0 := by
        rw [DualNumber.eps_mul_eps, map_zero]
      rw [Derivation.leibniz] at h0
      have := congrArg TrivSqZeroExt.snd h0
      simp at this
      linarith
    rw [hrep, map_add, Derivation.map_algebraMap, zero_add, Derivation.map_smul]
    simp [hdε]
