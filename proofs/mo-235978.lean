import OMAStatements.S_mo_235978
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_235978.main := by
  intro S _ _ P
  have h_bound : ∀ Z : Finset S, P.f Z ≤ 2 * (Z.card : ℤ) := by
    intro Z
    induction Z using Finset.induction_on with
    | empty => simp [P.empty]
    | @insert x Z hx ih =>
      have h_inter : Z ∩ {x} = ∅ := by
        ext z
        by_cases hz : z = x
        · subst z
          simp [hx]
        · simp [hz]
      have hs := P.submod Z {x}
      rw [Finset.union_singleton, h_inter, P.empty, add_zero] at hs
      have hx2 := P.singleton x
      have hc : ((insert x Z).card : ℤ) = (Z.card : ℤ) + 1 := by
        simp [hx]
      rw [hc]
      linarith
  have h_empty : OMA.S_mo_235978.dualFun P ∅ = 0 := by
    simp [OMA.S_mo_235978.dualFun]
  have h_mono : ∀ X Y : Finset S, X ⊆ Y →
      OMA.S_mo_235978.dualFun P X ≤ OMA.S_mo_235978.dualFun P Y := by
    intro X Y hXY
    have h_union : (Finset.univ \ Y) ∪ (Y \ X) = Finset.univ \ X := by
      ext z
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      constructor
      · rintro (hzY | ⟨_, hzX⟩)
        · exact fun hzX => hzY (hXY hzX)
        · exact hzX
      · intro hzX
        by_cases hzY : z ∈ Y
        · exact Or.inr ⟨hzY, hzX⟩
        · exact Or.inl hzY
    have h_inter : (Finset.univ \ Y) ∩ (Y \ X) = ∅ := by
      ext z
      by_cases hz : z ∈ Y <;> simp [hz]
    have hs := P.submod (Finset.univ \ Y) (Y \ X)
    rw [h_union, h_inter, P.empty, add_zero] at hs
    have hb := h_bound (Y \ X)
    have hcard_le : X.card ≤ Y.card := Finset.card_le_card hXY
    have hcard : ((Y \ X).card : ℤ) =
        (Y.card : ℤ) - (X.card : ℤ) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hXY,
        Nat.cast_sub hcard_le]
    dsimp [OMA.S_mo_235978.dualFun]
    linarith
  have h_submod : ∀ X Y : Finset S,
      OMA.S_mo_235978.dualFun P (X ∪ Y) +
          OMA.S_mo_235978.dualFun P (X ∩ Y) ≤
        OMA.S_mo_235978.dualFun P X + OMA.S_mo_235978.dualFun P Y := by
    intro X Y
    have h_union : Finset.univ \ (X ∪ Y) =
        (Finset.univ \ X) ∩ (Finset.univ \ Y) := by
      ext z
      by_cases hzX : z ∈ X <;>
        by_cases hzY : z ∈ Y <;>
        simp [hzX, hzY]
    have h_inter : Finset.univ \ (X ∩ Y) =
        (Finset.univ \ X) ∪ (Finset.univ \ Y) := by
      ext z
      by_cases hzX : z ∈ X <;>
        by_cases hzY : z ∈ Y <;>
        simp [hzX, hzY]
    have hc : ((X ∪ Y).card : ℤ) + ((X ∩ Y).card : ℤ) =
        (X.card : ℤ) + (Y.card : ℤ) := by
      exact_mod_cast Finset.card_union_add_card_inter X Y
    dsimp [OMA.S_mo_235978.dualFun]
    rw [h_union, h_inter]
    have hs := P.submod (Finset.univ \ X) (Finset.univ \ Y)
    linarith
  have h_singleton : ∀ x : S, OMA.S_mo_235978.dualFun P {x} ≤ 2 := by
    intro x
    have hf : P.f (Finset.univ \ {x}) ≤ P.f Finset.univ :=
      P.mono _ _ Finset.sdiff_subset
    simp only [OMA.S_mo_235978.dualFun, Finset.card_singleton, Nat.cast_one]
    linarith
  have h_match : ∀ X : Finset S,
      OMA.S_mo_235978.IsMatching (OMA.S_mo_235978.dualFun P) X ↔
        OMA.S_mo_235978.IsSpanning P.f (Finset.univ \ X) := by
    intro X
    simp only [OMA.S_mo_235978.IsMatching, OMA.S_mo_235978.IsSpanning,
      OMA.S_mo_235978.dualFun]
    constructor <;> intro h <;> linarith
  have h_span : ∀ X : Finset S,
      OMA.S_mo_235978.IsSpanning (OMA.S_mo_235978.dualFun P) X ↔
        OMA.S_mo_235978.IsMatching P.f (Finset.univ \ X) := by
    intro X
    have hle : X.card ≤ (Finset.univ : Finset S).card :=
      Finset.card_le_card (Finset.subset_univ X)
    have hc : ((Finset.univ \ X).card : ℤ) =
        ((Finset.univ : Finset S).card : ℤ) - (X.card : ℤ) := by
      rw [Finset.card_sdiff, Finset.inter_univ, Nat.cast_sub hle]
    simp only [OMA.S_mo_235978.IsSpanning, OMA.S_mo_235978.IsMatching,
      OMA.S_mo_235978.dualFun, Finset.sdiff_self, P.empty, add_zero]
    rw [hc]
    constructor <;> intro h <;> linarith
  have h_weight : ∀ (w : S → ℤ) (X : Finset S),
      OMA.S_mo_235978.weight w (Finset.univ \ X) =
        OMA.S_mo_235978.weight w Finset.univ -
          OMA.S_mo_235978.weight w X := by
    intro w X
    have h := Finset.sum_sdiff (f := w) (Finset.subset_univ X)
    simp only [OMA.S_mo_235978.weight]
    linarith
  refine ⟨h_empty, h_mono, h_submod, h_singleton, h_match, h_span, h_weight, ?_, ?_⟩
  · intro w t
    constructor
    · rintro ⟨X, hX, hwX⟩
      have hcomp : Finset.univ \ (Finset.univ \ X) = X := by
        ext z
        simp
      refine ⟨Finset.univ \ X, ?_, ?_⟩
      · apply (h_span (Finset.univ \ X)).2
        rw [hcomp]
        exact hX
      · rw [h_weight w X, hwX]
    · rintro ⟨Y, hY, hwY⟩
      refine ⟨Finset.univ \ Y, (h_span Y).1 hY, ?_⟩
      have hw := h_weight w Y
      linarith
  · intro w t
    constructor
    · rintro ⟨X, hX, hwX⟩
      have hcomp : Finset.univ \ (Finset.univ \ X) = X := by
        ext z
        simp
      refine ⟨Finset.univ \ X, ?_, ?_⟩
      · apply (h_match (Finset.univ \ X)).2
        rw [hcomp]
        exact hX
      · rw [h_weight w X, hwX]
    · rintro ⟨Y, hY, hwY⟩
      refine ⟨Finset.univ \ Y, (h_match Y).1 hY, ?_⟩
      have hw := h_weight w Y
      linarith
