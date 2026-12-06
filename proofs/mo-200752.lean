import OMAStatements.S_mo_200752
import Mathlib

/-!
The left side is a linear function `Φ` of the coevaluation tensor, and on a pure tensor
`u ⊗ φ` it gives `rid (map id φ (f (x ⊗ u)))` (induction on `f (x ⊗ u)`). The coevaluation
equals `∑ i, b i ⊗ b.coord i` for any basis `b`: both have the same image (the identity) under
the injective map `dualTensorHom ∘ comm`. Then expand by linearity.
-/

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_200752.main := by
  intro K X Y U _ _ _ _ _ _ _ _ f ι _ b x
  have key : ∀ (t : Y ⊗[K] U) (φ : Module.Dual K U),
      TensorProduct.rid K Y (TensorProduct.map LinearMap.id (contractRight K U)
        (TensorProduct.assoc K Y U (Module.Dual K U) (t ⊗ₜ φ))) =
      TensorProduct.rid K Y (TensorProduct.map LinearMap.id φ t) := by
    intro t φ
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y u => simp
    | add t s ht hs => simp only [TensorProduct.add_tmul, map_add, ht, hs]
  have hT : coevaluation K U 1 = ∑ i, b i ⊗ₜ[K] b.coord i := by
    have hinj : Function.Injective (dualTensorHom K U U ∘ₗ
        (TensorProduct.comm K U (Module.Dual K U)).toLinearMap) :=
      (dualTensorHom_bijective (R := K) (M := U) (N := U)).1.comp
        (TensorProduct.comm K U _).injective
    apply hinj
    rw [coevaluation_apply_one]
    refine LinearMap.ext fun m => ?_
    simp
    conv_rhs => rw [← (Module.Basis.ofVectorSpace K U).sum_repr m]
    simp only [Module.Basis.coe_ofVectorSpace]
  let Φ : U ⊗[K] Module.Dual K U →ₗ[K] Y :=
    (TensorProduct.rid K Y).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (contractRight K U) ∘ₗ
      (TensorProduct.assoc K Y U (Module.Dual K U)).toLinearMap ∘ₗ
      TensorProduct.map f LinearMap.id ∘ₗ
      (TensorProduct.assoc K X U (Module.Dual K U)).symm.toLinearMap ∘ₗ
      TensorProduct.mk K X _ x
  show Φ (coevaluation K U 1) = _
  rw [hT, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show TensorProduct.rid K Y (TensorProduct.map LinearMap.id (contractRight K U)
      (TensorProduct.assoc K Y U (Module.Dual K U) (TensorProduct.map f LinearMap.id
        ((TensorProduct.assoc K X U (Module.Dual K U)).symm (x ⊗ₜ (b i ⊗ₜ b.coord i)))))) = _
  rw [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply, key]
