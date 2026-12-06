import OMAStatements.S_mo_461162
import Mathlib

universe u v

open CategoryTheory Opposite TopologicalSpace TopCat OMA.S_mo_461162

theorem OMA.part2 :
    ¬ (∀ (X : TopCat.{u}) [DiscreteTopology X] (F : X.Presheaf (Type v)),
      F.IsSheaf → ∀ U : Opens X,
      Nonempty (F.obj (op U) ≃ Σ x : U, F.obj (op (pointOpen (x : X))))) := by
  intro h
  let F : (TopCat.of PUnit.{u+1}).Presheaf (Type v) := (Functor.const _).obj PUnit.{v+1}
  have hF : F.IsSheaf := TopCat.Presheaf.isSheaf_on_punit_of_isTerminal F
    (Limits.Types.isTerminalPUnit)
  obtain ⟨e⟩ := h (TopCat.of PUnit.{u+1}) F hF ⊥
  exact (e PUnit.unit).1.2.elim

theorem OMA.part1 (X : TopCat.{u}) [DiscreteTopology X] (F : X.Presheaf (Type v))
    (hF : F.IsSheaf) (U : Opens X) : Function.Bijective (pointRestrictions F U) := by
  let Ui : U → Opens X := fun x => pointOpen (x : X)
  have hle1 : iSup Ui ≤ U := iSup_le fun x => Set.singleton_subset_iff.mpr x.2
  have hle2 : U ≤ iSup Ui := fun x hx => by
    rw [Opens.mem_iSup]; exact ⟨⟨x, hx⟩, rfl⟩
  have key : ∀ (V W : Opens X) (f g : V ⟶ W) (a : F.obj (op W)), F.map f.op a = F.map g.op a := by
    intro V W f g a; rw [Subsingleton.elim f g]
  have comp : ∀ (V W Z : Opens X) (f : V ⟶ W) (g : W ⟶ Z) (h : V ⟶ Z) (a : F.obj (op Z)),
      F.map f.op (F.map g.op a) = F.map h.op a := by
    intro V W Z f g h a
    rw [← FunctorToTypes.map_comp_apply, ← op_comp, Subsingleton.elim (f ≫ g) h]
  constructor
  · intro s t hst
    let sf : ∀ x : U, F.obj (op (Ui x)) := pointRestrictions F U s
    have cpt : TopCat.Presheaf.IsCompatible F Ui sf := by
      intro i j
      simp only [sf, pointRestrictions]
      rw [comp _ _ _ _ _ (homOfLE (inf_le_left.trans (Set.singleton_subset_iff.mpr i.2))),
        comp _ _ _ _ _ (homOfLE (inf_le_left.trans (Set.singleton_subset_iff.mpr i.2)))]
    obtain ⟨g, _, hg⟩ := hF.isSheafUniqueGluing_types (U := Ui) sf cpt
    have h1 := hg (F.map (homOfLE hle1).op s) (fun i => by
      simp only [sf, pointRestrictions]; exact comp _ _ _ _ _ _ _)
    have h2 := hg (F.map (homOfLE hle1).op t) (fun i => by
      rw [show sf i = pointRestrictions F U t i from congrFun hst i]; exact comp _ _ _ _ _ _ _)
    have h3 : F.map (homOfLE hle1).op s = F.map (homOfLE hle1).op t := h1.trans h2.symm
    have h4 := congrArg (F.map (homOfLE hle2).op) h3
    rw [comp _ _ _ _ _ (𝟙 U), comp _ _ _ _ _ (𝟙 U)] at h4
    simpa using h4
  · intro g
    have cpt : TopCat.Presheaf.IsCompatible F Ui g := by
      intro i j
      by_cases hij : i = j
      · subst hij; exact key _ _ _ _ _
      · have hbot : Ui i ⊓ Ui j = ⊥ := by
          ext y
          simp only [Ui, pointOpen, Opens.coe_inf, Opens.coe_mk, Set.mem_inter_iff,
            Set.mem_singleton_iff, Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
          rintro rfl h
          exact hij (Subtype.ext h)
        have it := TopCat.Sheaf.isTerminalOfEqEmpty ⟨F, hF⟩ hbot
        have := (Limits.Types.isTerminalEquivUnique _ it)
        exact Subsingleton.elim _ _
    obtain ⟨s, hs, _⟩ := hF.isSheafUniqueGluing_types (U := Ui) g cpt
    refine ⟨F.map (homOfLE hle2).op s, funext fun x => ?_⟩
    simp only [pointRestrictions]
    rw [comp _ _ _ _ _ (Opens.leSupr Ui x)]
    exact hs x

theorem OMA.solution : type_of% @OMA.S_mo_461162.main := by
  exact ⟨fun X _ F hF U => OMA.part1 X F hF U, OMA.part2⟩
