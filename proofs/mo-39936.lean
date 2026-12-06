import OMAStatements.S_mo_39936
import Mathlib

open CategoryTheory OMA.S_mo_39936

namespace OMA.P_mo_39936

private lemma main_proof :
    ∀ {C : Type*} [Category C] {E : C} {IsLine : C → Prop}
      (p q : Presentation E IsLine), RepresentsSame p q →
        ∃! e : p.target ≅ q.target, p.quotient ≫ e.hom = q.quotient := by
  intro C _ E IsLine p q ⟨e, he⟩
  refine ⟨e, he, fun e' he' => ?_⟩
  apply Iso.ext
  haveI : Epi p.quotient := p.epi
  exact (cancel_epi p.quotient).mp (he'.trans he.symm)

end OMA.P_mo_39936

theorem OMA.solution : type_of% @OMA.S_mo_39936.main :=
  OMA.P_mo_39936.main_proof
