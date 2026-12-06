import OMAStatements.S_mo_441285
import Mathlib

/-!
The statement is false. On the two-point space `Bool` let `μ` give mass 3 to `true` and 1 to
`false`, and let `ν` give mass 2 to each point. Both have total mass 4 and `ν ≪ μ` (only the
empty set is `μ`-null). For any map `T` the mass that `μ.map T` gives to `{true}` is
`μ (T ⁻¹' {true})`, one of 0, 1, 3, 4, never 2.
-/

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441285.main) := by
  intro H
  have hac : (Measure.dirac true + Measure.dirac true + Measure.dirac false +
      Measure.dirac false : Measure Bool) ≪
      (Measure.dirac true + Measure.dirac true + Measure.dirac true + Measure.dirac false) := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    simp only [Measure.add_apply, add_eq_zero] at hs ⊢
    exact ⟨⟨hs.1.1, hs.2⟩, hs.2⟩
  obtain ⟨T, hTm, hT⟩ := H Bool
    (Measure.dirac true + Measure.dirac true + Measure.dirac true + Measure.dirac false)
    (Measure.dirac true + Measure.dirac true + Measure.dirac false + Measure.dirac false)
    (by simp only [Measure.add_apply, measure_univ]) hac
  have h2 : (Measure.dirac true + Measure.dirac true + Measure.dirac false +
      Measure.dirac false : Measure Bool) {true} =
      (Measure.dirac true + Measure.dirac true + Measure.dirac true + Measure.dirac false :
        Measure Bool) (T ⁻¹' {true}) := by
    rw [← Measure.map_apply hTm (MeasurableSet.singleton true), ← hT]
  rw [Measure.add_apply, Measure.add_apply, Measure.add_apply, Measure.add_apply,
    Measure.add_apply, Measure.add_apply] at h2
  cases hA : T true <;> cases hB : T false <;>
    norm_num [Measure.dirac_apply, Set.indicator, hA, hB] at h2
