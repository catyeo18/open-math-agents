import OMAStatements.S_mo_365809
import Mathlib

/-!
Groups: the lift is `Monoid.Coprod.lift f (zpowersHom B b)`; uniqueness from `Monoid.Coprod.hom_ext`
and `MonoidHom.ext_mint`. Modules: the lift is `f.coprod (toSpanSingleton R B b)`; uniqueness from
`LinearMap.prod_ext` and `LinearMap.ext_ring`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_365809.main := by
  refine ⟨fun A B _ _ f b => ?_, fun R A B _ _ _ _ _ f b => ?_⟩
  · refine ⟨Monoid.Coprod.lift f (zpowersHom B b), ⟨Monoid.Coprod.lift_comp_inl f _, ?_⟩, ?_⟩
    · rw [Monoid.Coprod.lift_apply_inr, zpowersHom_apply, toAdd_ofAdd, zpow_one]
    · rintro g ⟨hg1, hg2⟩
      apply Monoid.Coprod.hom_ext
      · rw [hg1, Monoid.Coprod.lift_comp_inl]
      · apply MonoidHom.ext_mint
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hg2, Monoid.Coprod.lift_apply_inr,
          zpowersHom_apply, toAdd_ofAdd, zpow_one]
  · refine ⟨f.coprod (LinearMap.toSpanSingleton R B b), ⟨LinearMap.coprod_inl _ _, ?_⟩, ?_⟩
    · rw [LinearMap.coprod_apply, map_zero, zero_add, LinearMap.toSpanSingleton_apply, one_smul]
    · rintro g ⟨hg1, hg2⟩
      apply LinearMap.prod_ext
      · rw [hg1, LinearMap.coprod_inl]
      · apply LinearMap.ext_ring
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.inr_apply, hg2,
          LinearMap.coprod_apply, map_zero, zero_add, LinearMap.toSpanSingleton_apply, one_smul]
