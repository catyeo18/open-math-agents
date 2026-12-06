import OMAStatements.S_mo_72584

open OMA.S_mo_72584

private theorem compatible_hamiltonians {A : Type*} [CommRing A] [Algebra ℝ A]
    (P Q : HamiltonianMap A) (hP : IsPoisson P) (hQ : IsPoisson Q)
    (hPQ : IsPoisson (P + Q)) (f g h : A) :
    tensorLieDerivative (Q f) P g h = -tensorLieDerivative (P f) Q g h ∧
    ⁅Q f, P g⁆ h = P (Q f g) h + tensorLieDerivative (Q f) P g h ∧
    ⁅Q f, P g⁆ h = -Q (P g f) h - tensorLieDerivative (P g) Q f h := by
  have jacobi (R : HamiltonianMap A) (hR : IsPoisson R) :
      R f (R g h) - R g (R f h) = R (R f g) h := by
    rw [← Derivation.commutator_apply, hR.2 f g]
  have sum_jacobi := jacobi (P + Q) hPQ
  simp only [LinearMap.add_apply, Derivation.add_apply, map_add] at sum_jacobi
  refine ⟨?_, ?_, ?_⟩
  · unfold tensorLieDerivative
    linear_combination (norm := abel) sum_jacobi - jacobi P hP - jacobi Q hQ
  · rw [Derivation.commutator_apply, tensorLieDerivative]
    abel
  · rw [Derivation.commutator_apply, tensorLieDerivative]
    abel

theorem OMA.solution : type_of% @OMA.S_mo_72584.main := by
  intro E _ _ _ G _ _ _ _ _ _ P Q hP hQ hPQ f g h
  exact compatible_hamiltonians P Q hP hQ hPQ f g h
