import OMAStatements.S_mo_270904
import Mathlib

open CategoryTheory

universe u

theorem OMA.largeGroupCat : ∃ (C : Type) (_ : Category.{u+1} C),
    ¬ LocallySmall.{u} C ∧ ∃ F : C ⥤ Type u, F.ReflectsIsomorphisms := by
  refine ⟨SingleObj (Multiplicative (Type u → ZMod 2)), inferInstance, ?_,
    (Functor.const _).obj PUnit, ⟨fun f _ => inferInstance⟩⟩
  intro h
  have h1 : Small.{u} (SingleObj.star (Multiplicative (Type u → ZMod 2)) ⟶
      SingleObj.star (Multiplicative (Type u → ZMod 2))) := h.hom_small _ _
  have hs : Small.{u} (Multiplicative (Type u → ZMod 2)) := h1
  classical
  have h2 : Small.{u} (Type u) := small_of_injective
    (f := fun α : Type u => Multiplicative.ofAdd
      (fun β : Type u => if β = α then (1 : ZMod 2) else 0))
    (by
      intro a b hab
      have h3 := congrFun (congrArg Multiplicative.toAdd hab) a
      by_contra hne
      simp at h3
      exact hne h3)
  exact not_small_type h2

theorem OMA.solution : type_of% @OMA.S_mo_270904.main := by
  exact OMA.largeGroupCat
