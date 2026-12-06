import OMAStatements.S_mo_458265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458265.main := by
  intro G q g hg
  let f : OMA.S_mo_458265.InfiniteCyclic ⟶ GrpCat.of G := GrpCat.ofHom (zpowersHom G g)
  have hs : ∀ x, ProfiniteGrp.ProfiniteCompletion.lift f
      (ProfiniteGrp.ProfiniteCompletion.etaFn OMA.S_mo_458265.InfiniteCyclic x) = f x :=
    fun x => CategoryTheory.ConcreteCategory.congr_hom
      (ProfiniteGrp.ProfiniteCompletion.lift_eta f) x
  have h1 : ProfiniteGrp.ProfiniteCompletion.lift f OMA.S_mo_458265.generator = g := by
    refine (hs (Multiplicative.ofAdd (1:ℤ))).trans ?_
    change g ^ (1:ℤ) = g
    exact zpow_one g
  refine ⟨ProfiniteGrp.ProfiniteCompletion.lift f, ?_, h1⟩
  apply ProfiniteGrp.ProfiniteCompletion.lift_unique
  apply GrpCat.hom_ext
  apply MonoidHom.ext_mint
  change q (ProfiniteGrp.ProfiniteCompletion.lift f OMA.S_mo_458265.generator) =
    OMA.S_mo_458265.generator
  rw [h1, hg]
