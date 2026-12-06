import OMAStatements.S_mo_424268

namespace OMA.S_mo_424268_Proof

open CategoryTheory

private abbrev ZMod0 : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

private def complexA : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ZMod0
  d i j := if i = 1 ∧ j = 2 then 𝟙 ZMod0 else 0
  shape i j hij := by
    change ¬ (i + 1 = j) at hij
    by_cases h : i = 1 ∧ j = 2
    · exfalso
      apply hij
      omega
    · simp [h]
  d_comp_d' i j k _ _ := by
    by_cases hij : i = 1 ∧ j = 2
    · have hjk : ¬ (j = 1 ∧ k = 2) := by omega
      have _ := hjk
      simp [hij]
    · simp [hij]

private def complexZero : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ZMod0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.zero_comp

private def mapF : complexA ⟶ complexZero where
  f i := if i = 1 then 𝟙 ZMod0 else 0
  comm' i j _ := by
    by_cases hij : i = 1 ∧ j = 2
    · simp [complexA, complexZero, hij]
      exact Limits.comp_zero.symm
    · simp [complexA, complexZero, hij]

private def homAlpha : Homotopy mapF (0 : complexA ⟶ complexZero) where
  hom i j := if i = 2 ∧ j = 1 then 𝟙 ZMod0 else 0
  zero i j hji := by
    change ¬ (j + 1 = i) at hji
    dsimp [complexA, complexZero]
    by_cases h : i = 2 ∧ j = 1
    · exfalso
      apply hji
      omega
    · simp [h]
      rfl
  comm i := by
    have hprev : prevD i (fun x y => if x = 2 ∧ y = 1 then 𝟙 ZMod0 else 0 :
        ∀ x y, complexA.X x ⟶ complexZero.X y) = 0 := by
      simp [prevD, complexZero]
      rfl
    have hdnext : dNext i (fun x y => if x = 2 ∧ y = 1 then 𝟙 ZMod0 else 0 :
        ∀ x y, complexA.X x ⟶ complexZero.X y) = if i = 1 then 𝟙 ZMod0 else 0 := by
      have hrel : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
      rw [dNext_eq _ hrel]
      dsimp [complexA, complexZero]
      by_cases hi : i = 1
      · subst hi
        simp
      · simp [hi]
        rfl
    rw [hprev, hdnext]
    simp [mapF]
    exact (add_zero _).symm

private def homBeta : Homotopy (0 : complexZero ⟶ complexZero) 0 where
  hom i j := if i = 1 ∧ j = 0 then 𝟙 ZMod0 else 0
  zero i j hji := by
    change ¬ (j + 1 = i) at hji
    dsimp [complexZero]
    by_cases h : i = 1 ∧ j = 0
    · exfalso
      apply hji
      omega
    · simp [h]
      rfl
  comm i := by
    have hprev : prevD i (fun x y => if x = 1 ∧ y = 0 then 𝟙 ZMod0 else 0 :
        ∀ x y, complexZero.X x ⟶ complexZero.X y) = 0 := by
      simp [prevD, complexZero]
      rfl
    have hdnext : dNext i (fun x y => if x = 1 ∧ y = 0 then 𝟙 ZMod0 else 0 :
        ∀ x y, complexZero.X x ⟶ complexZero.X y) = 0 := by
      have hrel : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
      rw [dNext_eq _ hrel]
      simp [complexZero]
      rfl
    rw [hprev, hdnext]
    simp

end OMA.S_mo_424268_Proof

/-- Proof of `OMA.S_mo_424268.main`: refutes raw homotopy interchange using
`complexA` (with single nonzero differential `d 1 2 = 𝟙 ℤ`), `complexZero` (with zero
differentials), `mapF` (`f 1 = 𝟙 ℤ`, else `0`), `α : Homotopy mapF 0` supported at `(2, 1)`,
and `β : Homotopy 0 0` supported at `(1, 0)`, whose composites differ on `hom 1 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_424268.main := by
  intro h
  have heq := h OMA.S_mo_424268_Proof.complexA OMA.S_mo_424268_Proof.complexZero
    OMA.S_mo_424268_Proof.complexZero OMA.S_mo_424268_Proof.mapF 0 0 0
    OMA.S_mo_424268_Proof.homAlpha OMA.S_mo_424268_Proof.homBeta
  have h10 := congrArg (fun γ => (γ.hom 1 0) (1 : ℤ)) heq
  dsimp [Homotopy.trans, Homotopy.compRight, Homotopy.compLeft] at h10
  simp only [add_zero, zero_add] at h10
  simp [OMA.S_mo_424268_Proof.mapF, OMA.S_mo_424268_Proof.homBeta,
    OMA.S_mo_424268_Proof.ZMod0] at h10
  change (0 : ℤ) = 1 at h10
  exact absurd h10 (by decide)
