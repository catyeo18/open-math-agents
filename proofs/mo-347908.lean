import OMAStatements.S_mo_347908
import Mathlib

open Polynomial
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_347908.main := by
  intro K L _ _ _ _ _ _ _ n f α perm g _ _ _ _ hperm y S
  have hyint : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hS : ∀ σ : L ≃ₐ[K] L, MvPolynomial.aeval (fun i => α (perm σ i)) g = σ y := by
    intro σ
    have h1 := DFunLike.congr_fun (MvPolynomial.comp_aeval (f := (α : Fin n → L))
      (σ : L →ₐ[K] L)) g
    rw [show (fun i => α (perm σ i)) = fun i => (σ : L →ₐ[K] L) (α i) from
      funext fun i => (hperm σ i).symm]
    exact h1.symm
  have hmonic : ((minpoly K y).map (algebraMap K L)).Monic := (minpoly.monic hyint).map _
  have hsplit : ((minpoly K y).map (algebraMap K L)).Splits :=
    Normal.splits inferInstance y
  have hsep : ((minpoly K y).map (algebraMap K L)).Separable :=
    (show (minpoly K y).Separable from Algebra.IsSeparable.isSeparable K y).map
  have hroots : ((minpoly K y).map (algebraMap K L)).roots = S.val := by
    refine (Multiset.Nodup.ext (nodup_roots hsep) S.nodup).mpr (fun z => ?_)
    rw [Polynomial.mem_roots hmonic.ne_zero, Finset.mem_val, Finset.mem_image]
    constructor
    · intro hz
      have hz' : Polynomial.aeval z (minpoly K y) = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map]
        exact hz
      have h2 : minpoly K y = minpoly K z :=
        minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hyint) hz' (minpoly.monic hyint)
      obtain ⟨σ, hσ⟩ := (isConjRoot_iff_exists_algEquiv (K := K) (x := z) (y := y)).mp h2.symm
      exact ⟨σ, Finset.mem_univ _, (hS σ).trans hσ⟩
    · rintro ⟨σ, _, rfl⟩
      rw [hS σ]
      show Polynomial.eval (σ y) ((minpoly K y).map (algebraMap K L)) = 0
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply,
        minpoly.aeval, map_zero]
  have hM : (minpoly K y).map (algebraMap K L) = ∏ z ∈ S, (X - C z) := by
    conv_lhs => rw [hsplit.eq_prod_roots_of_monic hmonic, hroots]
    rfl
  refine ⟨hM, fun P hP => ?_⟩
  exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective (hP.trans hM.symm)
