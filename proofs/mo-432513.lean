import OMAStatements.S_mo_432513
import Mathlib

/-!
# Proof for mo-432513: Joint survival function of pointwise minimum of i.i.d. walks

Rewrites the pointwise minimum condition `b t < min_i X i ω t` as the intersection over all
`i : Fin (M + 1)` of `{ω | ∀ t ∈ times, b t < X i ω t}`, applies independence (`hind Finset.univ`)
to factor the measure of the intersection, and equates each factor using identical distributions.
-/

open MeasureTheory ProbabilityTheory

/-- Proof of `OMA.S_mo_432513.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_432513.main := by
  intro Ω _ μ _ M X hind hmeas hident times b
  let S : Set (ℕ → ℝ) := {f | ∀ t ∈ times, b t < f t}
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = ⋂ t ∈ times, (fun f : ℕ → ℝ => f t) ⁻¹' Set.Ioi (b t) := by
      ext f
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi]
    rw [hS_eq]
    exact MeasurableSet.iInter fun t =>
      MeasurableSet.iInter fun _ => measurableSet_Ioi.preimage (measurable_pi_apply t)
  have hset :
      {ω | ∀ t ∈ times, b t < (Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin (M + 1) => X i ω t))} =
        ⋂ i : Fin (M + 1), X i ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.lt_inf'_iff, Finset.mem_univ, forall_true_left,
      Set.mem_iInter, Set.mem_preimage, S]
    exact ⟨fun h i t ht => h t ht i, fun h t ht i => h i t ht⟩
  have hprod : μ (⋂ i : Fin (M + 1), X i ⁻¹' S) = ∏ i : Fin (M + 1), μ (X i ⁻¹' S) := by
    have hae := hind Finset.univ (f := fun i => X i ⁻¹' S)
      (fun i _ => ⟨S, hS_meas, rfl⟩)
    simpa [Finset.mem_univ, Set.iInter_true] using hae
  rw [hset, hprod]
  have hfactor : ∀ i : Fin (M + 1), μ (X i ⁻¹' S) = μ {ω | ∀ t ∈ times, b t < X 0 ω t} := by
    intro i
    have hpre : X 0 ⁻¹' S = {ω | ∀ t ∈ times, b t < X 0 ω t} := rfl
    rw [← hpre, ← Measure.map_apply (hmeas i) hS_meas, ← Measure.map_apply (hmeas 0) hS_meas,
      hident i]
  rw [Finset.prod_congr rfl (fun i _ => hfactor i), Finset.prod_const, Finset.card_fin]
