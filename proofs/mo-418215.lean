import OMAStatements.S_mo_418215
import Mathlib

open OMA.S_mo_418215
open MeasureTheory Metric Set

theorem OMA.solution : type_of% @OMA.S_mo_418215.main := by
  intro d _hd A hA _hApos ε r _hr hrε f hf
  let E := EuclideanSpace ℝ (Fin d)
  let B : Set E := thickening ε A \ A
  let c : ENNReal := f r * (volume (ball (0 : E) r) - volume A)
  have hm : Measurable (fun z : E × E => f (dist z.1 z.2)) :=
    hf.measurable.comp (measurable_fst.dist measurable_snd)
  have hswap :
      (∫⁻ x in B, ∫⁻ y in A, f (dist x y)) =
        ∫⁻ y in A, ∫⁻ x in B, f (dist x y) :=
    lintegral_lintegral_swap (f := fun x y : E => f (dist x y)) hm.aemeasurable
  change c * volume A ≤ ∫⁻ x in B, ∫⁻ y in A, f (dist x y)
  rw [hswap, ← setLIntegral_const A c]
  apply setLIntegral_mono' hA
  intro y hy
  have hsubset : ball y r \ A ⊆ B := by
    intro x hx
    exact ⟨ball_subset_thickening hy ε (ball_subset_ball hrε hx.1), hx.2⟩
  have hvolume : volume (ball (0 : E) r) - volume A ≤ volume (ball y r \ A) := by
    rw [← Measure.addHaar_ball_center (volume : Measure E) y r]
    apply tsub_le_iff_right.mpr
    have hcover : ball y r ⊆ (ball y r \ A) ∪ A := by
      intro x hx
      by_cases hxA : x ∈ A
      · exact Or.inr hxA
      · exact Or.inl ⟨hx, hxA⟩
    calc
      volume (ball y r) ≤ volume ((ball y r \ A) ∪ A) := measure_mono hcover
      _ ≤ volume (ball y r \ A) + volume A := measure_union_le _ _
  calc
    c ≤ f r * volume (ball y r \ A) := mul_le_mul_right hvolume (f r)
    _ = ∫⁻ x in ball y r \ A, f r := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in ball y r \ A, f (dist x y) := by
      apply setLIntegral_mono' (measurableSet_ball.diff hA)
      intro x hx
      exact hf (mem_ball.mp hx.1).le
    _ ≤ ∫⁻ x in B, f (dist x y) :=
      lintegral_mono' (Measure.restrict_mono hsubset le_rfl) le_rfl
