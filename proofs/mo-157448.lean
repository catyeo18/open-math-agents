-- Credit: @zhibuzhibu
import OMAStatements.S_mo_157448

namespace OMA.Work

open Subgroup

theorem centralizer_of_witnesses {G : Type*} [Group G]
    (w : ∀ x : {x : G // x ∉ center G},
      {y : G // y ∉ centralizer ({x.val} : Set G)}) :
    centralizer (closure (Set.range (fun x => (w x).val)) : Set G) = center G := by
  classical
  apply le_antisymm
  · intro g hg
    by_contra hz
    apply (w ⟨g, hz⟩).property
    apply mem_centralizer_singleton_iff.mpr
    exact mem_centralizer_iff.mp hg _ (subset_closure ⟨⟨g, hz⟩, rfl⟩)
  · exact center_le_centralizer _

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_157448.main := by
  intro G _
  classical
  apply le_antisymm
  · refine le_iInf fun w => ?_
    exact iInf_le_of_le ⟨_, OMA.Work.centralizer_of_witnesses w⟩ le_rfl
  · refine le_iInf fun H => ?_
    have witnesses : ∀ x : {x : G // x ∉ Subgroup.center G},
        ∃ y : G, y ∈ H.val ∧
          y ∉ Subgroup.centralizer ({x.val} : Set G) := by
      intro x
      by_contra! h
      apply x.property
      apply H.property.le
      exact Subgroup.mem_centralizer_iff.mpr fun y hy =>
        Subgroup.mem_centralizer_singleton_iff.mp (h y hy)
    choose y hyH hyC using witnesses
    let w : ∀ x : {x : G // x ∉ Subgroup.center G},
        {y : G // y ∉ Subgroup.centralizer ({x.val} : Set G)} :=
      fun x => ⟨y x, hyC x⟩
    refine iInf_le_of_le w ?_
    apply (Subgroup.closure_le _).mpr
    rintro z ⟨x, rfl⟩
    exact hyH x
