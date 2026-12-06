import OMAStatements.S_mo_471946

open OMA.S_mo_471946
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_471946.main := by
  classical
  letI : TopologicalSpace Bool := observationTopology
  letI : MeasurableSpace Bool := borel Bool
  letI : BorelSpace Bool := ⟨rfl⟩
  have observation_partition (s : Set Bool) :
      s = (if true ∈ s then {true} else ∅) ∪ (if false ∈ s then {false} else ∅) := by
    ext b
    cases b <;> by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [ht, hf]
  have hOpen : IsOpen ({true} : Set Bool) := by
    change false ∈ ({true} : Set Bool) → true ∈ ({true} : Set Bool)
    simp
  have hClosed : IsClosed ({false} : Set Bool) := by
    constructor
    change false ∈ (({false} : Set Bool)ᶜ) → true ∈ (({false} : Set Bool)ᶜ)
    simp
  have hTrue : MeasurableSet ({true} : Set Bool) := hOpen.measurableSet
  have hFalse : MeasurableSet ({false} : Set Bool) := hClosed.measurableSet
  refine ⟨?_, ⟨hClosed, by simp, ?_⟩, ?_⟩
  · intro s
    rw [observation_partition s]
    apply MeasurableSet.union
    · by_cases ht : true ∈ s <;> simp [ht, hTrue]
    · by_cases hf : false ∈ s <;> simp [hf, hFalse]
  · intro f hf
    by_contra hne
    have hopen := (isClosed_singleton (x := f true)).isOpen_compl.preimage hf
    change false ∈ f ⁻¹' (({f true} : Set ℝ)ᶜ) →
      true ∈ f ⁻¹' (({f true} : Set ℝ)ᶜ) at hopen
    simpa using hopen (by simpa using hne)
  · intro Ω m P hP E hdec hE
    let X : Ω → Bool := fun ω => decide (ω ∈ E)
    have hXt : X ⁻¹' ({true} : Set Bool) = E := by
      ext ω
      simp [X]
    have hXf : X ⁻¹' ({false} : Set Bool) = Eᶜ := by
      ext ω
      simp [X]
    have hX : Measurable X := by
      intro s hs
      rw [observation_partition s, Set.preimage_union]
      apply MeasurableSet.union
      · by_cases ht : true ∈ s <;> simp [ht, hXt, hE]
      · by_cases hf : false ∈ s <;> simp [hf, hXf, hE.compl]
    refine ⟨hX, ⟨?_⟩, ?_, ?_⟩
    · rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]
    · rw [Measure.map_apply hX hTrue, hXt]
    · rw [Measure.map_apply hX hFalse, hXf]
