import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2_H2_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R2.H2.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R2.H2.R1
-- Credit: @Andolini001

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2_H2_R1.H2 := by
  classical
  intro A _ _
  letI : Fintype A := Fintype.ofFinite A
  refine ⟨Fintype.card A, ?_⟩
  intro n
  let Q := A ⧸ (nsmulAddMonoidHom (α := A) (2 ^ n)).range
  letI : Fintype Q := Fintype.ofFinite Q
  have hcard : Fintype.card Q ≤ Fintype.card A := by
    exact Fintype.card_le_of_surjective
      (fun a : A => Quotient.mk (QuotientAddGroup.leftRel ((nsmulAddMonoidHom (α := A) (2 ^ n)).range)) a)
      (by
        intro x
        induction x using Quotient.inductionOn with
        | h a => exact ⟨a, rfl⟩)
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  exact ⟨⟨fun x => ⟨(e x).val, lt_of_lt_of_le (e x).isLt hcard⟩, by
    intro x y hxy
    have hv : (e x).val = (e y).val :=
      congrArg (fun z : Fin (Fintype.card A) => z.val) hxy
    exact e.injective (Fin.ext hv)⟩⟩
