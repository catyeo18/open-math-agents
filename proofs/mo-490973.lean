import OMAStatements.S_mo_490973
import Mathlib

/-!
Every object `[n]` of the simplex category receives a map from `[0]`, so every leg of the cocone
factors through the leg at `[0]`. Two maps out of the colimit that agree after the leg at `[0]`
therefore agree after every leg, hence are equal.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_490973.main := by
  intro C _ F c hc
  constructor
  intro Z g h hgh
  refine hc.hom_ext fun j => ?_
  obtain ⟨f⟩ : Nonempty (j ⟶ Opposite.op (SimplexCategory.mk 0)) :=
    ⟨(SimplexCategory.const (SimplexCategory.mk 0) j.unop 0).op⟩
  rw [← c.w f, Category.assoc, Category.assoc, hgh]
