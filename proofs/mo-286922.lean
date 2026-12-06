import OMAStatements.S_mo_286922
theorem OMA.solution : type_of% @OMA.S_mo_286922.main := by
  intro n
  classical
  refine ⟨fun i => if i = 0 then Finset.univ.image (fun j : Fin n => (MvPolynomial.X j : MvPolynomial (Fin n) ℂ)) else ∅, ?_, ?_, ?_, ?_⟩
  · intro i P hP
    by_cases h : i = 0
    · simp only [h, if_true, Finset.mem_image, Finset.mem_univ, true_and] at hP
      obtain ⟨j, rfl⟩ := hP
      refine ⟨(MvPolynomial.X_prime (i := j)).irreducible, ?_⟩
      simp
    · simp [h] at hP
  · intro P ⟨_, h1, _⟩
    simp at h1
  · intro i j k hij hik hjk P hP Q hQ
    by_cases h : i = 0
    · have : j ≠ 0 := fun hj => hij (h.trans hj.symm)
      simp [this] at hQ
    · simp [h] at hP
  · refine ⟨fun i => MvPolynomial.X i, MvPolynomial.algebraicIndependent_X _ _, ?_⟩
    intro i
    exact ⟨0, by simp⟩
