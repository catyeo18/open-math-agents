import OMAStatements.S_mo_373265
import Mathlib

open OMA.S_mo_373265

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373265.main) := by
  intro h
  have hsub : Subsingleton (StrongDual ℝ (StrongDual ℝ PUnit)) := by
    constructor
    intro f g
    have hd : Subsingleton (StrongDual ℝ PUnit) := by
      constructor
      intro a b
      ext x
      have : x = 0 := Subsingleton.elim _ _
      rw [this, map_zero, map_zero]
    ext φ
    rw [Subsingleton.elim φ 0, map_zero, map_zero]
  obtain ⟨g, -, hg⟩ := h ℝ PUnit 0 (fun y => ⟨0, Subsingleton.elim _ _⟩) (by
    have : (fun x : WeakDual ℝ (StrongDual ℝ ℝ) =>
        ((0 : StrongDual ℝ (StrongDual ℝ ℝ) →L[ℝ] StrongDual ℝ (StrongDual ℝ PUnit)) x :
          WeakDual ℝ (StrongDual ℝ PUnit))) = fun _ => 0 := by
      funext x
      rfl
    rw [this]
    exact continuous_const)
  let J : StrongDual ℝ (StrongDual ℝ ℝ) := NormedSpace.inclusionInDoubleDual ℝ ℝ 1
  have h1 := hg J
  have h0 := hg 0
  simp only [ContinuousLinearMap.zero_apply] at h1 h0
  have hJ : J = 0 := h1.symm.trans h0
  have : J (ContinuousLinearMap.id ℝ ℝ) = 1 := by
    simp [J]
  rw [hJ] at this
  simp at this
