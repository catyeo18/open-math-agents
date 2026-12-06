import OMAStatements.S_mo_294535

/-!
# Proof of MathOverflow 294535

Any set `X : Type w` is the coproduct `∐ (_ : X), PUnit` in `Type w`.
Both `constantSheaf` functors are left adjoints (hence preserve colimits) and preserve finite
limits (in particular terminal objects `PUnit`), and `F : Sheaf K (Type w) ⥤ Sheaf J (Type w)`
is a left adjoint preserving finite limits (hence preserves both colimits and terminal objects).
Thus `F` carries `constantSheaf K PUnit` to a terminal sheaf `≅ constantSheaf J PUnit`, and
commutes with the `X`-indexed coproduct to yield
`F.obj ((constantSheaf K (Type w)).obj X) ≅ (constantSheaf J (Type w)).obj X`.
-/

namespace OMA.S_mo_294535_proof

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_294535

private def punitCoprodCocone (X : Type*) : Cocone (Discrete.functor (fun _ : X => PUnit)) where
  pt := X
  ι := Discrete.natTrans fun x => TypeCat.ofHom fun _ => x.as

private def isColimitPunitCoprodCocone (X : Type*) : IsColimit (punitCoprodCocone X) where
  desc s := TypeCat.ofHom fun x => s.ι.app ⟨x⟩ PUnit.unit
  fac _ _ := by ext ⟨⟩; rfl
  uniq s m hm := by
    ext x
    exact ConcreteCategory.congr_hom (hm ⟨x⟩) PUnit.unit

private noncomputable def isTerminalOfPreserves {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    (G : C₁ ⥤ C₂) {X : C₁} (hX : IsTerminal X) [PreservesFiniteLimits G] :
    IsTerminal (G.obj X) :=
  let hl : IsLimit (G.mapCone (asEmptyCone X)) := isLimitOfPreserves G hX
  let c (Y : C₂) : Cone (Functor.empty C₁ ⋙ G) :=
    { pt := Y, π := { app := fun j => j.as.elim, naturality := fun j => j.as.elim } }
  IsTerminal.ofUniqueHom (fun Y => hl.lift (c Y)) fun Y m => hl.uniq (c Y) m fun j => j.as.elim

private lemma main_proof : type_of% @OMA.S_mo_294535.main := by
  intro C D _ _ J K F _ _ X
  haveI : (constantSheaf K (Type _)).IsLeftAdjoint := inferInstance
  haveI : (constantSheaf J (Type _)).IsLeftAdjoint := inferInstance
  haveI : PreservesFiniteLimits (constantSheaf K (Type _)) := by
    unfold constantSheaf; infer_instance
  haveI : PreservesFiniteLimits (constantSheaf J (Type _)) := by
    unfold constantSheaf; infer_instance
  have hterm_Type : IsTerminal (PUnit : Type _) :=
    IsTerminal.ofUniqueHom (fun _ => TypeCat.ofHom fun _ => PUnit.unit) fun _ _ => rfl
  let hterm_K : IsTerminal ((constantSheaf K (Type _)).obj PUnit) :=
    isTerminalOfPreserves (constantSheaf K (Type _)) hterm_Type
  let hterm_FK : IsTerminal (F.obj ((constantSheaf K (Type _)).obj PUnit)) :=
    isTerminalOfPreserves F hterm_K
  let hterm_J : IsTerminal ((constantSheaf J (Type _)).obj PUnit) :=
    isTerminalOfPreserves (constantSheaf J (Type _)) hterm_Type
  let isoUnit : F.obj ((constantSheaf K (Type _)).obj PUnit) ≅
      (constantSheaf J (Type _)).obj PUnit :=
    hterm_FK.uniqueUpToIso hterm_J
  let diagIso : (Discrete.functor (fun _ : X => PUnit) ⋙ constantSheaf K (Type _) ⋙ F) ≅
      (Discrete.functor (fun _ : X => PUnit) ⋙ constantSheaf J (Type _)) :=
    NatIso.ofComponents (fun _ => isoUnit) (by
      intro ⟨x⟩ ⟨y⟩ f
      rcases f with ⟨⟨h⟩⟩
      cases h
      simp)
  let hc1 : IsColimit ((constantSheaf K (Type _) ⋙ F).mapCocone (punitCoprodCocone X)) :=
    isColimitOfPreserves (constantSheaf K (Type _) ⋙ F) (isColimitPunitCoprodCocone X)
  let c2 := (constantSheaf J (Type _)).mapCocone (punitCoprodCocone X)
  let hc2 : IsColimit c2 :=
    isColimitOfPreserves (constantSheaf J (Type _)) (isColimitPunitCoprodCocone X)
  let hc2' : IsColimit ((Cocone.precompose diagIso.symm.inv).obj c2) :=
    (IsColimit.precomposeInvEquiv diagIso.symm c2).symm hc2
  exact ⟨hc1.coconePointUniqueUpToIso hc2'⟩

end OMA.S_mo_294535_proof

open OMA.S_mo_294535_proof in
theorem OMA.solution : type_of% @OMA.S_mo_294535.main := main_proof
