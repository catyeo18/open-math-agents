import OMAStatements.S_mo_378386

/-!
# Action of the symmetric algebra of a quotient via transverse directional derivatives

Source: https://mathoverflow.net/questions/378386

Given a linear section `sectionMap : (E ⧸ F) →ₗ[ℝ] E` of `F.mkQ`, each `v : E ⧸ F`
acts on `smoothFunctions E` by directional differentiation along `sectionMap v`.
Because second Fréchet derivatives of `C^∞` functions are symmetric, these directional
derivatives pairwise commute in `Module.End ℝ (smoothFunctions E)`. They therefore
generate a commutative subalgebra, allowing `SymmetricAlgebra.lift` to extend the
directional derivative map uniquely to an `ℝ`-algebra homomorphism on `SymmetricAlgebra ℝ (E ⧸ F)`.
-/

namespace OMA.P_mo_378386

open scoped ContDiff

private lemma contDiff_fderiv_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : OMA.S_mo_378386.smoothFunctions E) (w : E) :
    ContDiff ℝ ∞ (fun x : E => fderiv ℝ f.val x w) := by
  have hf : ContDiff ℝ ∞ f.val := f.property
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f.val) :=
    hf.fderiv_right (by simp)
  exact hfd.clm_apply contDiff_const

private lemma fderiv_apply_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : OMA.S_mo_378386.smoothFunctions E) (w₁ w₂ x : E) :
    fderiv ℝ (fun y : E => fderiv ℝ f.val y w₂) x w₁ =
      fderiv ℝ (fun y : E => fderiv ℝ f.val y w₁) x w₂ := by
  have hf : ContDiff ℝ ∞ f.val := f.property
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f.val) :=
    hf.fderiv_right (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f.val) x :=
    (hfd.differentiable (by simp)).differentiableAt
  have eval_eq : ∀ w₁ w₂ : E,
      fderiv ℝ (fun y : E => fderiv ℝ f.val y w₂) x w₁ =
        (fderiv ℝ (fderiv ℝ f.val) x w₁) w₂ := by
    intro a b
    have hclm := (hdiff.hasFDerivAt).clm_apply (hasFDerivAt_const b x)
    have hfd_eq := hclm.fderiv
    have happ := congrArg (fun L : E →L[ℝ] ℝ => L a) hfd_eq
    simpa using happ
  rw [eval_eq w₁ w₂, eval_eq w₂ w₁]
  have h2 : minSmoothness ℝ 2 ≤ ∞ := by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  exact (hf.contDiffAt.isSymmSndFDerivAt h2).eq w₁ w₂

private noncomputable def dirDerivOp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : E) :
    Module.End ℝ (OMA.S_mo_378386.smoothFunctions E) where
  toFun f := ⟨fun x => fderiv ℝ f.val x w, contDiff_fderiv_apply f w⟩
  map_add' f g := by
    ext x
    have hf : DifferentiableAt ℝ f.val x :=
      ((show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp)).differentiableAt
    have hg : DifferentiableAt ℝ g.val x :=
      ((show ContDiff ℝ ∞ g.val from g.property).differentiable (by simp)).differentiableAt
    change fderiv ℝ (f.val + g.val) x w = fderiv ℝ f.val x w + fderiv ℝ g.val x w
    rw [fderiv_add hf hg]
    rfl
  map_smul' c f := by
    ext x
    have hf : DifferentiableAt ℝ f.val x :=
      ((show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp)).differentiableAt
    change fderiv ℝ (c • f.val) x w = c * fderiv ℝ f.val x w
    rw [fderiv_const_smul hf]
    rfl

private noncomputable def dirDerivMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Submodule ℝ E) (sectionMap : (E ⧸ F) →ₗ[ℝ] E) :
    (E ⧸ F) →ₗ[ℝ] Module.End ℝ (OMA.S_mo_378386.smoothFunctions E) where
  toFun v := dirDerivOp (sectionMap v)
  map_add' u v := by
    ext f x
    change fderiv ℝ f.val x (sectionMap (u + v)) =
      fderiv ℝ f.val x (sectionMap u) + fderiv ℝ f.val x (sectionMap v)
    rw [sectionMap.map_add, (fderiv ℝ f.val x).map_add]
  map_smul' c v := by
    ext f x
    change fderiv ℝ f.val x (sectionMap (c • v)) = c * fderiv ℝ f.val x (sectionMap v)
    rw [sectionMap.map_smul, (fderiv ℝ f.val x).map_smul, smul_eq_mul]

private lemma dirDerivMap_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Submodule ℝ E) (sectionMap : (E ⧸ F) →ₗ[ℝ] E) (u v : E ⧸ F) :
    dirDerivMap F sectionMap u * dirDerivMap F sectionMap v =
      dirDerivMap F sectionMap v * dirDerivMap F sectionMap u := by
  ext f x
  change fderiv ℝ (fun y : E => fderiv ℝ f.val y (sectionMap v)) x (sectionMap u) =
    fderiv ℝ (fun y : E => fderiv ℝ f.val y (sectionMap u)) x (sectionMap v)
  exact fderiv_apply_comm f (sectionMap u) (sectionMap v) x

private lemma prove_main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Submodule ℝ E) (sectionMap : (E ⧸ F) →ₗ[ℝ] E),
    F.mkQ.comp sectionMap = LinearMap.id →
    ∃! D : SymmetricAlgebra ℝ (E ⧸ F) →ₐ[ℝ]
        Module.End ℝ (OMA.S_mo_378386.smoothFunctions E),
      ∀ v f x, ((D (SymmetricAlgebra.ι ℝ (E ⧸ F) v)) f).val x =
        fderiv ℝ f.val x (sectionMap v) := by
  intro E _ _ F sectionMap _hsec
  let A := Module.End ℝ (OMA.S_mo_378386.smoothFunctions E)
  let dMap : (E ⧸ F) →ₗ[ℝ] A := dirDerivMap F sectionMap
  let S : Subalgebra ℝ A := Algebra.adjoin ℝ (Set.range dMap)
  have hcomm_gen : ∀ a ∈ Set.range dMap, ∀ b ∈ Set.range dMap, a * b = b * a := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    exact dirDerivMap_comm F sectionMap u v
  have hcomm_S : ∀ x y : S, x * y = y * x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    apply Subtype.ext
    change x * y = y * x
    induction hx using Algebra.adjoin_induction with
    | mem a ha =>
      induction hy using Algebra.adjoin_induction with
      | mem b hb => exact hcomm_gen a ha b hb
      | algebraMap r => exact (Algebra.commutes r a).symm
      | add b₁ b₂ _ _ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
      | mul b₁ b₂ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, mul_assoc]
    | algebraMap r => exact Algebra.commutes r y
    | add a₁ a₂ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
    | mul a₁ a₂ _ _ ih₁ ih₂ => rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
  let commS : CommSemiring S :=
    { (inferInstance : Semiring S) with mul_comm := hcomm_S }
  let dS : (E ⧸ F) →ₗ[ℝ] S :=
    { toFun := fun v => ⟨dMap v, Algebra.subset_adjoin ⟨v, rfl⟩⟩
      map_add' := fun u v => Subtype.ext (dMap.map_add u v)
      map_smul' := fun c v => Subtype.ext (dMap.map_smul c v) }
  let D : SymmetricAlgebra ℝ (E ⧸ F) →ₐ[ℝ] A :=
    S.val.comp (@SymmetricAlgebra.lift ℝ (E ⧸ F) _ _ _ S commS _ dS)
  refine ⟨D, ?_, ?_⟩
  · intro v f x
    have h1 : D (SymmetricAlgebra.ι ℝ (E ⧸ F) v) = dMap v := by
      simp only [D, AlgHom.comp_apply]
      rw [@SymmetricAlgebra.lift_ι_apply ℝ (E ⧸ F) _ _ _ S commS _ dS v]
      rfl
    rw [h1]
    rfl
  · intro D' hD'
    apply AlgHom.ext
    intro p
    induction p using SymmetricAlgebra.induction with
    | algebraMap r => rw [D'.commutes, D.commutes]
    | ι v =>
      have h1 : D (SymmetricAlgebra.ι ℝ (E ⧸ F) v) = dMap v := by
        simp only [D, AlgHom.comp_apply]
        rw [@SymmetricAlgebra.lift_ι_apply ℝ (E ⧸ F) _ _ _ S commS _ dS v]
        rfl
      rw [h1]
      ext f x
      exact hD' v f x
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, ha, hb]

end OMA.P_mo_378386

/-- Proves that a linear section `sectionMap` of `E → E ⧸ F` induces a unique `ℝ`-algebra
homomorphism from `SymmetricAlgebra ℝ (E ⧸ F)` to `Module.End ℝ (smoothFunctions E)`
mapping each generator `v` to directional differentiation along `sectionMap v`. -/
theorem OMA.solution : type_of% @OMA.S_mo_378386.main :=
  OMA.P_mo_378386.prove_main
