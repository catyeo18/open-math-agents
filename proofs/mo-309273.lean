import OMAStatements.S_mo_309273

theorem OMA.solution : type_of% @OMA.S_mo_309273.main := by
  intro F Ω _ _ _ _ _
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  have : IsAlgClosure ℚ (AlgebraicClosure F) := ⟨inferInstance, inferInstance⟩
  have : Normal ℚ (AlgebraicClosure F) := IsAlgClosure.normal ℚ _
  refine ⟨⟨IsAlgClosed.lift⟩, ?_, fun x => Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly _ x⟩
  intro f g
  set E := f.fieldRange
  let e0 : AlgebraicClosure F →ₐ[ℚ] E := 
    { toFun := fun x => ⟨f x, x, rfl⟩
      map_one' := Subtype.ext f.map_one
      map_mul' := fun a b => Subtype.ext (f.map_mul a b)
      map_zero' := Subtype.ext f.map_zero
      map_add' := fun a b => Subtype.ext (f.map_add a b)
      commutes' := fun r => Subtype.ext (f.commutes r) }
  have he0 : ∀ x, (e0 x : Ω) = f x := fun x => rfl
  have hbij : Function.Bijective e0 := by
    refine ⟨fun a b h => f.injective (by
      have := congrArg Subtype.val h
      exact this), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.mp hy
    exact ⟨x, Subtype.ext (he0 x)⟩
  let e := AlgEquiv.ofBijective e0 hbij
  have hN : Normal ℚ E := Normal.of_algEquiv e
  have hmem : ∀ x, g x ∈ E := by
    intro x
    have h := @AlgHom.fieldRange_of_normal ℚ Ω _ _ _ E hN (g.comp e.symm.toAlgHom)
    rw [← h]
    exact ⟨e x, by
      show g (e.symm (e x)) = g x
      rw [e.symm_apply_apply]⟩
  let σ0 : AlgebraicClosure F →ₐ[ℚ] AlgebraicClosure F :=
    e.symm.toAlgHom.comp (g.codRestrict E.toSubalgebra hmem)
  have hσ0 : f.comp σ0 = g := by
    ext x
    have h1 : e (σ0 x) = ⟨g x, hmem x⟩ := by
      show e (e.symm _) = _
      rw [AlgEquiv.apply_symm_apply]
      rfl
    have h2 := congrArg Subtype.val h1
    show f (σ0 x) = g x
    rw [← he0]
    exact h2
  refine ⟨AlgEquiv.ofBijective σ0 (Algebra.IsAlgebraic.algHom_bijective σ0), ?_, ?_⟩
  · exact hσ0
  · intro τ hτ
    ext x
    apply f.injective
    have h1 := congrArg (fun h => h x) hτ
    have h2 := congrArg (fun h => h x) hσ0
    simp at h1 h2
    simp [h1, h2]
