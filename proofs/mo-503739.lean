import OMAStatements.S_mo_503739
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_503739.main := by
  intro L M _ _ _ _ _ _ G _ pb K
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective K.toSubmodule.subtype
    (by simp)
  refine ⟨fun n => LinearMap.mk ⟨fun f => f.compLinearMap K.toSubmodule.subtype,
      fun _ _ => by ext; rfl⟩ (fun _ _ => by ext; rfl), ?_, ?_, ?_⟩
  · intro n g
    refine ⟨g.compLinearMap P, ?_⟩
    ext x
    show g _ = g _
    congr 1
    funext i
    exact LinearMap.congr_fun hP (x i)
  · intro n f x; rfl
  · intro n f x
    cases n with
    | zero => rfl
    | succ n =>
      simp only [OMA.S_mo_503739.differential, OMA.S_mo_503739.actionSum,
        OMA.S_mo_503739.bracketSum]
      congr 1
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      split_ifs <;> try rfl
      refine congrArg _ (congrArg f (funext fun k => ?_))
      refine Fin.cases ?_ ?_ k <;> intros <;> rfl
