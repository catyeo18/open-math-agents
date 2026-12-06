import OMAStatements.S_mo_359033
import Mathlib

/-!
Take `c z = min 1 (infEDist z π.support)`. It is continuous, bounded by 1, and vanishes exactly on
the (closed) support. Since `X × Y` is second countable, `π` gives no mass to the complement of its
support, so `∫⁻ c ∂π = 0`; and for any measure `γ`, `∫⁻ c ∂γ = 0` iff `c = 0` `γ`-a.e. iff
`γ π.supportᶜ = 0`.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_359033.main := by
  intro X Y _ _ _ _ _ _ _ _ μ ν π _ _
  have hπ : π π.supportᶜ = 0 := Measure.measure_compl_support
  let c : X × Y → ENNReal := fun z => min 1 (Metric.infEDist z π.support)
  have hc : Continuous c := continuous_const.min Metric.continuous_infEDist
  have hzero : ∀ z, c z = 0 ↔ z ∈ π.support := by
    intro z
    rw [← Measure.isClosed_support.closure_eq, Metric.mem_closure_iff_infEDist_zero]
    constructor
    · intro h
      rcases min_choice (1 : ENNReal) (Metric.infEDist z π.support) with h' | h'
      · exact absurd (h'.symm.trans h) one_ne_zero
      · exact h'.symm.trans h
    · intro h
      show min 1 (Metric.infEDist z π.support) = 0
      exact le_antisymm ((min_le_right _ _).trans_eq h) zero_le
  have hae : ∀ γ : Measure (X × Y), (∫⁻ z, c z ∂γ = 0 ↔ γ π.supportᶜ = 0) := by
    intro γ
    rw [lintegral_eq_zero_iff hc.measurable, Filter.EventuallyEq, ae_iff]
    have hs : {a | ¬ c a = (0 : X × Y → ENNReal) a} = π.supportᶜ := by
      ext z
      simp [hzero]
    rw [hs]
  refine ⟨c, hc, fun z => min_le_left _ _, hzero, fun γ _ => ?_⟩
  have h0 : ∫⁻ z, c z ∂π = 0 := (hae π).2 hπ
  rw [h0]
  exact ⟨zero_le, hae γ⟩
