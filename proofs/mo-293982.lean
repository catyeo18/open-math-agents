import OMAStatements.S_mo_293982
open OMA.S_mo_293982

private lemma mo293982_det_scalar (F : Type*) [Field F] (a : Fˣ) :
    D F (scalar F a) = a ^ 2 := by
  apply Units.ext
  change Matrix.det (Matrix.diagonal (fun _ : Fin 2 => (a : F))) = (a : F) ^ 2
  simp [Matrix.det_diagonal, Fin.prod_univ_two, pow_two]

private lemma mo293982_det_surjective (F : Type*) [Field F] :
    Function.Surjective (D F) := by
  intro u
  let diag (a : Fˣ) : Matrix (Fin 2) (Fin 2) F :=
    Matrix.diagonal (fun i => if i = 0 then (a : F) else 1)
  have hmul (a b : Fˣ) : diag a * diag b = diag (a * b) := by
    simp only [diag, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  have hone : diag 1 = 1 := by
    simp [diag]
  let g : G F := ⟨diag u, diag u⁻¹, by simp [hmul, hone], by simp [hmul, hone]⟩
  refine ⟨g, Units.ext ?_⟩
  change Matrix.det (diag u) = (u : F)
  simp [diag, Matrix.det_diagonal, Fin.prod_univ_two]

theorem OMA.solution : type_of% @OMA.S_mo_293982.main := by
  intro F _ hfactor
  have hsurj := mo293982_det_surjective F
  refine ⟨?_, ?_, ?_⟩
  · intro ψ
    constructor
    · intro h
      obtain ⟨χ, hχ⟩ := hfactor ψ
      refine ⟨χ, ⟨hχ, ?_⟩, ?_⟩
      · intro a
        simpa only [hχ, MonoidHom.comp_apply, mo293982_det_scalar] using h a
      · intro χ' hχ'
        apply MonoidHom.ext
        intro u
        obtain ⟨g, rfl⟩ := hsurj u
        have heq : χ'.comp (D F) = χ.comp (D F) := hχ'.1.symm.trans hχ
        exact DFunLike.congr_fun heq g
    · rintro ⟨χ, ⟨rfl, hχ⟩, _⟩ a
      simpa only [MonoidHom.comp_apply, mo293982_det_scalar] using hχ a
  · intro χ U
    constructor
    · rintro ⟨hs, hU⟩ x ⟨a, u, hu, rfl⟩
      obtain ⟨g, rfl⟩ := hsurj u
      rw [map_mul, hU g hu, mul_one]
      simpa only [MonoidHom.comp_apply, mo293982_det_scalar] using hs a
    · intro h
      constructor
      · intro a
        rw [MonoidHom.comp_apply, mo293982_det_scalar]
        exact h (a ^ 2) ⟨a, 1, U.one_mem, (mul_one _).symm⟩
      · intro g hg
        exact h (D F g) ⟨1, D F g, hg, by simp⟩
  · intro χ U r
    have hsets :
        {n : ℕ | ∀ g : G F, D F g ∈ U n → (χ.comp (D F)) g = 1} =
        {n : ℕ | ∀ u ∈ U n, χ u = 1} := by
      ext n
      constructor
      · intro hn u hu
        obtain ⟨g, rfl⟩ := hsurj u
        exact hn g hu
      · intro hn g hg
        exact hn (D F g) hg
    rw [hsets]
