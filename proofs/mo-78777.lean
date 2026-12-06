import OMAStatements.S_mo_78777
import Mathlib
open MvPolynomial OMA.S_mo_78777

theorem OMA.mem_rad_iff (p : MvPolynomial (Fin 2) ℝ) (f : MvPolynomial (Fin 2) ℂ) :
    f ∈ (swappedIdeal p).radical ↔ ∀ z ∈ zeroLocus ℂ (swappedIdeal p), aeval z f = 0 := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]; rfl

theorem OMA.eval_prod (q : MvPolynomial (Fin 2) ℂ) (s : Finset ℝ) (z : Fin 2 → ℂ) :
    aeval z (realFactorProduct q s) = ∏ r ∈ s, (aeval z q - (r:ℂ)) := by
  simp [realFactorProduct, map_prod]

theorem OMA.solution : type_of% @OMA.S_mo_78777.main := by
  intro p
  have hS : ∀ z : Fin 2 → ℂ, aeval z symmetricCoordinate = (z 0 + z 1)/2 := by
    intro z; simp [symmetricCoordinate]; ring
  have hA : ∀ z : Fin 2 → ℂ, aeval z antisymmetricCoordinate = (z 0 - z 1)/(2*Complex.I) := by
    intro z
    simp only [antisymmetricCoordinate, map_mul, aeval_C, map_sub, aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have hI : (2*Complex.I) ≠ 0 := by simp
  constructor
  · rintro ⟨hfin, hconj⟩
    refine ⟨hfin.toFinset.image (fun z => ((z 0 + z 1)/2).re),
      hfin.toFinset.image (fun z => ((z 0 - z 1)/(2*Complex.I)).re), ?_, ?_⟩
    · rw [OMA.mem_rad_iff]; intro z hz
      rw [OMA.eval_prod, Finset.prod_eq_zero_iff]
      refine ⟨((z 0 + z 1)/2).re, Finset.mem_image.2 ⟨z, hfin.mem_toFinset.2 hz, rfl⟩, ?_⟩
      rw [hS, sub_eq_zero]
      symm
      apply Complex.conj_eq_iff_re.mp
      rw [hconj z hz]
      simp [map_div₀, add_comm, map_ofNat]
    · rw [OMA.mem_rad_iff]; intro z hz
      rw [OMA.eval_prod, Finset.prod_eq_zero_iff]
      refine ⟨((z 0 - z 1)/(2*Complex.I)).re, Finset.mem_image.2 ⟨z, hfin.mem_toFinset.2 hz, rfl⟩, ?_⟩
      rw [hA, sub_eq_zero]
      symm
      apply Complex.conj_eq_iff_re.mp
      rw [hconj z hz]
      simp [map_div₀, map_ofNat]
      field_simp
      ring
  · rintro ⟨s, t, hs, ht⟩
    rw [OMA.mem_rad_iff] at hs ht
    have key : ∀ z ∈ zeroLocus ℂ (swappedIdeal p), ∃ a ∈ s, ∃ b ∈ t,
        z = ![(a:ℂ) + Complex.I * b, (a:ℂ) - Complex.I * b] := by
      intro z hz
      have h1 := hs z hz
      have h2 := ht z hz
      rw [OMA.eval_prod, Finset.prod_eq_zero_iff] at h1 h2
      obtain ⟨a, ha, ea⟩ := h1
      obtain ⟨b, hb, eb⟩ := h2
      rw [hS, sub_eq_zero, div_eq_iff two_ne_zero] at ea
      rw [hA, sub_eq_zero, div_eq_iff hI] at eb
      refine ⟨a, ha, b, hb, ?_⟩
      funext i
      fin_cases i
      · simp; linear_combination (ea + eb)/2
      · simp; linear_combination (ea - eb)/2
    refine ⟨?_, ?_⟩
    · apply Set.Finite.subset ((s ×ˢ t).image
        (fun ab : ℝ × ℝ => ![(ab.1:ℂ) + Complex.I * ab.2, (ab.1:ℂ) - Complex.I * ab.2])).finite_toSet
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := key z hz
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
      exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    · intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := key z hz
      apply Complex.ext <;> simp
