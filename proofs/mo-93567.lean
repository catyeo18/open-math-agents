import OMAStatements.S_mo_93567
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_93567.main := by
  intro C _ _ A a _ _
  have key : ∀ (B : ℕ ⥤ C) (α : B ⟶ A),
      (∀ n : ℕ, IsPullback (B.map (homOfLE (Nat.le_succ n))) (α.app n)
        (α.app (n + 1)) (A.map (homOfLE (Nat.le_succ n)))) → NatTrans.Equifibered α := by
    intro B α hsucc
    have h1 : ∀ (i j : ℕ) (hij : i ≤ j),
        IsPullback (B.map (homOfLE hij)) (α.app i) (α.app j) (A.map (homOfLE hij)) := by
      intro i j hij
      induction j, hij using Nat.le_induction with
      | base =>
        have e : (homOfLE (le_refl i) : i ⟶ i) = 𝟙 i := Subsingleton.elim _ _
        rw [e, B.map_id, A.map_id]
        exact IsPullback.of_horiz_isIso ⟨by simp⟩
      | succ j hij ih =>
        have e : (homOfLE (Nat.le_succ_of_le hij) : i ⟶ j + 1) =
            homOfLE hij ≫ homOfLE (Nat.le_succ j) := Subsingleton.elim _ _
        rw [e, B.map_comp, A.map_comp]
        exact ih.paste_horiz (hsucc j)
    intro i j g
    have e : g = homOfLE (leOfHom g) := Subsingleton.elim _ _
    rw [e]
    exact h1 i j (leOfHom g)
  constructor
  · intro hVK B b α f h hsucc
    exact hVK b α f h (key B α hsucc)
  · intro H F' c' α f h hα
    exact H F' c' α f h (fun n => hα (homOfLE (Nat.le_succ n)))
