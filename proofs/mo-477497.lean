import OMAStatements.S_mo_477497
import Mathlib

theorem mq_dist (P Q : EuclideanSpace ℝ (Fin 2)) :
    dist P Q = √((P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem mq_line {P Q X : EuclideanSpace ℝ (Fin 2)} (h : X ∈ line[ℝ, P, Q]) :
    ∃ r : ℝ, X 0 = P 0 + r * (Q 0 - P 0) ∧ X 1 = P 1 + r * (Q 1 - P 1) := by
  obtain ⟨r, hr⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 h
  refine ⟨r, ?_, ?_⟩ <;>
  · rw [← hr, AffineMap.lineMap_apply]
    simp
    ring

theorem mq_cross (P Q R : EuclideanSpace ℝ (Fin 2)) (h : AffineIndependent ℝ ![P, Q, R]) :
    (Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0) ≠ 0 := by
  intro hc
  rw [affineIndependent_iff_not_collinear_set] at h
  apply h
  rw [collinear_iff_of_mem (p₀ := P) (by simp)]
  by_cases hQ : Q = P
  · refine ⟨R -ᵥ P, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [hQ]⟩
    · exact ⟨1, by simp⟩
  · have hne : Q 0 - P 0 ≠ 0 ∨ Q 1 - P 1 ≠ 0 := by
      by_contra hh
      push Not at hh
      apply hQ
      ext i
      fin_cases i
      · simpa [sub_eq_zero] using hh.1
      · simpa [sub_eq_zero] using hh.2
    refine ⟨Q -ᵥ P, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · rcases hne with h0 | h1
      · refine ⟨(p 0 - P 0) / (Q 0 - P 0), ?_⟩
        ext i
        fin_cases i
        · simp; field_simp; ring
        · simp; field_simp; linear_combination hc
      · refine ⟨(p 1 - P 1) / (Q 1 - P 1), ?_⟩
        ext i
        fin_cases i
        · simp; field_simp; linear_combination -hc
        · simp; field_simp; ring

noncomputable def MDz (a1 a2 d1 d2 s t : ℝ) : ℝ := 4*(s-t)*(a1*d2-a2*d1)^2

noncomputable def NFx (a1 a2 d1 d2 s t : ℝ) : ℝ := -4*a1^3*d2^2*s*t + 4*a1^3*d2^2*s + 8*a1^2*a2*d1*d2*s*t - 8*a1^2*a2*d1*d2*s + 4*a1^2*d1*d2^2*s*t - 4*a1^2*d1*d2^2*t - 4*a1*a2^2*d1^2*s*t + 4*a1*a2^2*d1^2*s - 8*a1*a2*d1^2*d2*s*t + 8*a1*a2*d1^2*d2*t + 4*a2^2*d1^3*s*t - 4*a2^2*d1^3*t

noncomputable def NFy (a1 a2 d1 d2 s t : ℝ) : ℝ := -4*a1^2*a2*d2^2*s*t + 4*a1^2*a2*d2^2*s + 4*a1^2*d2^3*s*t - 4*a1^2*d2^3*t + 8*a1*a2^2*d1*d2*s*t - 8*a1*a2^2*d1*d2*s - 8*a1*a2*d1*d2^2*s*t + 8*a1*a2*d1*d2^2*t - 4*a2^3*d1^2*s*t + 4*a2^3*d1^2*s + 4*a2^2*d1^2*d2*s*t - 4*a2^2*d1^2*d2*t

noncomputable def NO1x (a1 a2 d1 d2 s t : ℝ) : ℝ := 2*a1^3*d2^2*s - 2*a1^3*d2^2*t - 2*a1^2*a2*d1*d2*s + 2*a1^2*a2*d1*d2*t + 2*a1*a2^2*d2^2*s - 2*a1*a2^2*d2^2*t - 2*a1*a2*d1^2*d2*s + 2*a1*a2*d1^2*d2*t - 2*a1*a2*d2^3*s + 2*a1*a2*d2^3*t - 2*a2^3*d1*d2*s + 2*a2^3*d1*d2*t + 2*a2^2*d1^3*s - 2*a2^2*d1^3*t + 2*a2^2*d1*d2^2*s - 2*a2^2*d1*d2^2*t

noncomputable def NO1y (a1 a2 d1 d2 s t : ℝ) : ℝ := -2*a1^3*d1*d2*s + 2*a1^3*d1*d2*t + 2*a1^2*a2*d1^2*s - 2*a1^2*a2*d1^2*t + 2*a1^2*d1^2*d2*s - 2*a1^2*d1^2*d2*t + 2*a1^2*d2^3*s - 2*a1^2*d2^3*t - 2*a1*a2^2*d1*d2*s + 2*a1*a2^2*d1*d2*t - 2*a1*a2*d1^3*s + 2*a1*a2*d1^3*t - 2*a1*a2*d1*d2^2*s + 2*a1*a2*d1*d2^2*t + 2*a2^3*d1^2*s - 2*a2^3*d1^2*t

noncomputable def NO2x (a1 a2 d1 d2 s t : ℝ) : ℝ := 2*a1^3*d2^2*s^2 - 2*a1^3*d2^2*s*t - 2*a1^2*a2*d1*d2*s^2 + 2*a1^2*a2*d1*d2*s*t + 2*a1*a2^2*d2^2*s^2 - 2*a1*a2^2*d2^2*s*t - 2*a1*a2*d1^2*d2*s*t + 2*a1*a2*d1^2*d2*t^2 - 2*a1*a2*d2^3*s*t + 2*a1*a2*d2^3*t^2 - 2*a2^3*d1*d2*s^2 + 2*a2^3*d1*d2*s*t + 2*a2^2*d1^3*s*t - 2*a2^2*d1^3*t^2 + 2*a2^2*d1*d2^2*s*t - 2*a2^2*d1*d2^2*t^2

noncomputable def NO2y (a1 a2 d1 d2 s t : ℝ) : ℝ := -2*a1^3*d1*d2*s^2 + 2*a1^3*d1*d2*s*t + 2*a1^2*a2*d1^2*s^2 - 2*a1^2*a2*d1^2*s*t + 2*a1^2*d1^2*d2*s*t - 2*a1^2*d1^2*d2*t^2 + 2*a1^2*d2^3*s*t - 2*a1^2*d2^3*t^2 - 2*a1*a2^2*d1*d2*s^2 + 2*a1*a2^2*d1*d2*s*t - 2*a1*a2*d1^3*s*t + 2*a1*a2*d1^3*t^2 - 2*a1*a2*d1*d2^2*s*t + 2*a1*a2*d1*d2^2*t^2 + 2*a2^3*d1^2*s^2 - 2*a2^3*d1^2*s*t

noncomputable def NO3x (a1 a2 d1 d2 s t : ℝ) : ℝ := -2*a1^3*a2*d2*s^2 + 2*a1^3*a2*d2*s + 2*a1^3*d2^2*s^2 - 2*a1^3*d2^2*s*t + 2*a1^3*d2^2*s - 2*a1^3*d2^2*t + 2*a1^2*a2^2*d1*s^2 - 2*a1^2*a2^2*d1*s - 2*a1^2*a2*d1*d2*s^2 + 6*a1^2*a2*d1*d2*s*t - 6*a1^2*a2*d1*d2*s + 2*a1^2*a2*d1*d2*t - 2*a1*a2^3*d2*s^2 + 2*a1*a2^3*d2*s - 4*a1*a2^2*d1^2*s*t + 4*a1*a2^2*d1^2*s + 2*a1*a2^2*d2^2*s^2 + 2*a1*a2^2*d2^2*s*t - 2*a1*a2^2*d2^2*s - 2*a1*a2^2*d2^2*t - 2*a1*a2*d1^2*d2*s*t + 2*a1*a2*d1^2*d2*t - 2*a1*a2*d2^3*s*t + 2*a1*a2*d2^3*t + 2*a2^4*d1*s^2 - 2*a2^4*d1*s - 2*a2^3*d1*d2*s^2 - 2*a2^3*d1*d2*s*t + 2*a2^3*d1*d2*s + 2*a2^3*d1*d2*t + 2*a2^2*d1^3*s*t - 2*a2^2*d1^3*t + 2*a2^2*d1*d2^2*s*t - 2*a2^2*d1*d2^2*t

noncomputable def NO3y (a1 a2 d1 d2 s t : ℝ) : ℝ := 2*a1^4*d2*s^2 - 2*a1^4*d2*s - 2*a1^3*a2*d1*s^2 + 2*a1^3*a2*d1*s - 2*a1^3*d1*d2*s^2 - 2*a1^3*d1*d2*s*t + 2*a1^3*d1*d2*s + 2*a1^3*d1*d2*t + 2*a1^2*a2^2*d2*s^2 - 2*a1^2*a2^2*d2*s + 2*a1^2*a2*d1^2*s^2 + 2*a1^2*a2*d1^2*s*t - 2*a1^2*a2*d1^2*s - 2*a1^2*a2*d1^2*t - 4*a1^2*a2*d2^2*s*t + 4*a1^2*a2*d2^2*s + 2*a1^2*d1^2*d2*s*t - 2*a1^2*d1^2*d2*t + 2*a1^2*d2^3*s*t - 2*a1^2*d2^3*t - 2*a1*a2^3*d1*s^2 + 2*a1*a2^3*d1*s - 2*a1*a2^2*d1*d2*s^2 + 6*a1*a2^2*d1*d2*s*t - 6*a1*a2^2*d1*d2*s + 2*a1*a2^2*d1*d2*t - 2*a1*a2*d1^3*s*t + 2*a1*a2*d1^3*t - 2*a1*a2*d1*d2^2*s*t + 2*a1*a2*d1*d2^2*t + 2*a2^3*d1^2*s^2 - 2*a2^3*d1^2*s*t + 2*a2^3*d1^2*s - 2*a2^3*d1^2*t

noncomputable def NO4x (a1 a2 d1 d2 s t : ℝ) : ℝ := -2*a1^3*d2^2*s*t + 2*a1^3*d2^2*s + 2*a1^2*a2*d1*d2*s*t - 2*a1^2*a2*d1*d2*s + 4*a1^2*d1*d2^2*s*t - 4*a1^2*d1*d2^2*t - 2*a1*a2^2*d2^2*s*t + 2*a1*a2^2*d2^2*s - 6*a1*a2*d1^2*d2*s*t - 2*a1*a2*d1^2*d2*s + 2*a1*a2*d1^2*d2*t^2 + 6*a1*a2*d1^2*d2*t + 2*a1*a2*d2^3*s*t - 2*a1*a2*d2^3*s + 2*a1*a2*d2^3*t^2 - 2*a1*a2*d2^3*t - 2*a1*d1^2*d2^2*t^2 + 2*a1*d1^2*d2^2*t - 2*a1*d2^4*t^2 + 2*a1*d2^4*t + 2*a2^3*d1*d2*s*t - 2*a2^3*d1*d2*s + 2*a2^2*d1^3*s*t + 2*a2^2*d1^3*s - 2*a2^2*d1^3*t^2 - 2*a2^2*d1^3*t - 2*a2^2*d1*d2^2*s*t + 2*a2^2*d1*d2^2*s - 2*a2^2*d1*d2^2*t^2 + 2*a2^2*d1*d2^2*t + 2*a2*d1^3*d2*t^2 - 2*a2*d1^3*d2*t + 2*a2*d1*d2^3*t^2 - 2*a2*d1*d2^3*t

noncomputable def NO4y (a1 a2 d1 d2 s t : ℝ) : ℝ := 2*a1^3*d1*d2*s*t - 2*a1^3*d1*d2*s - 2*a1^2*a2*d1^2*s*t + 2*a1^2*a2*d1^2*s - 2*a1^2*d1^2*d2*s*t + 2*a1^2*d1^2*d2*s - 2*a1^2*d1^2*d2*t^2 + 2*a1^2*d1^2*d2*t + 2*a1^2*d2^3*s*t + 2*a1^2*d2^3*s - 2*a1^2*d2^3*t^2 - 2*a1^2*d2^3*t + 2*a1*a2^2*d1*d2*s*t - 2*a1*a2^2*d1*d2*s + 2*a1*a2*d1^3*s*t - 2*a1*a2*d1^3*s + 2*a1*a2*d1^3*t^2 - 2*a1*a2*d1^3*t - 6*a1*a2*d1*d2^2*s*t - 2*a1*a2*d1*d2^2*s + 2*a1*a2*d1*d2^2*t^2 + 6*a1*a2*d1*d2^2*t + 2*a1*d1^3*d2*t^2 - 2*a1*d1^3*d2*t + 2*a1*d1*d2^3*t^2 - 2*a1*d1*d2^3*t - 2*a2^3*d1^2*s*t + 2*a2^3*d1^2*s + 4*a2^2*d1^2*d2*s*t - 4*a2^2*d1^2*d2*t - 2*a2*d1^4*t^2 + 2*a2*d1^4*t - 2*a2*d1^2*d2^2*t^2 + 2*a2*d1^2*d2^2*t

noncomputable def NZx (a1 a2 d1 d2 s t : ℝ) : ℝ := a1^4*d1*s^2 - a1^4*d1*s - a1^3*d1^2*s^2 - 2*a1^3*d1^2*s*t + 2*a1^3*d1^2*s + a1^3*d1^2*t + a1^3*d2^2*s^2 - 2*a1^3*d2^2*s*t + 2*a1^3*d2^2*s - a1^3*d2^2*t + 2*a1^2*a2^2*d1*s^2 - 2*a1^2*a2^2*d1*s - 2*a1^2*a2*d1*d2*s^2 + 2*a1^2*a2*d1*d2*t + 2*a1^2*d1^3*s*t - a1^2*d1^3*s + a1^2*d1^3*t^2 - 2*a1^2*d1^3*t + 2*a1^2*d1*d2^2*s*t - a1^2*d1*d2^2*s + a1^2*d1*d2^2*t^2 - 2*a1^2*d1*d2^2*t - a1*a2^2*d1^2*s^2 - 2*a1*a2^2*d1^2*s*t + 2*a1*a2^2*d1^2*s + a1*a2^2*d1^2*t + a1*a2^2*d2^2*s^2 - 2*a1*a2^2*d2^2*s*t + 2*a1*a2^2*d2^2*s - a1*a2^2*d2^2*t - 2*a1*a2*d1^2*d2*s + 2*a1*a2*d1^2*d2*t^2 - 2*a1*a2*d2^3*s + 2*a1*a2*d2^3*t^2 - a1*d1^4*t^2 + a1*d1^4*t - 2*a1*d1^2*d2^2*t^2 + 2*a1*d1^2*d2^2*t - a1*d2^4*t^2 + a1*d2^4*t + a2^4*d1*s^2 - a2^4*d1*s - 2*a2^3*d1*d2*s^2 + 2*a2^3*d1*d2*t + 2*a2^2*d1^3*s*t + a2^2*d1^3*s - a2^2*d1^3*t^2 - 2*a2^2*d1^3*t + 2*a2^2*d1*d2^2*s*t + a2^2*d1*d2^2*s - a2^2*d1*d2^2*t^2 - 2*a2^2*d1*d2^2*t

noncomputable def NZy (a1 a2 d1 d2 s t : ℝ) : ℝ := a1^4*d2*s^2 - a1^4*d2*s - 2*a1^3*d1*d2*s^2 + 2*a1^3*d1*d2*t + 2*a1^2*a2^2*d2*s^2 - 2*a1^2*a2^2*d2*s + a1^2*a2*d1^2*s^2 - 2*a1^2*a2*d1^2*s*t + 2*a1^2*a2*d1^2*s - a1^2*a2*d1^2*t - a1^2*a2*d2^2*s^2 - 2*a1^2*a2*d2^2*s*t + 2*a1^2*a2*d2^2*s + a1^2*a2*d2^2*t + 2*a1^2*d1^2*d2*s*t + a1^2*d1^2*d2*s - a1^2*d1^2*d2*t^2 - 2*a1^2*d1^2*d2*t + 2*a1^2*d2^3*s*t + a1^2*d2^3*s - a1^2*d2^3*t^2 - 2*a1^2*d2^3*t - 2*a1*a2^2*d1*d2*s^2 + 2*a1*a2^2*d1*d2*t - 2*a1*a2*d1^3*s + 2*a1*a2*d1^3*t^2 - 2*a1*a2*d1*d2^2*s + 2*a1*a2*d1*d2^2*t^2 + a2^4*d2*s^2 - a2^4*d2*s + a2^3*d1^2*s^2 - 2*a2^3*d1^2*s*t + 2*a2^3*d1^2*s - a2^3*d1^2*t - a2^3*d2^2*s^2 - 2*a2^3*d2^2*s*t + 2*a2^3*d2^2*s + a2^3*d2^2*t + 2*a2^2*d1^2*d2*s*t - a2^2*d1^2*d2*s + a2^2*d1^2*d2*t^2 - 2*a2^2*d1^2*d2*t + 2*a2^2*d2^3*s*t - a2^2*d2^3*s + a2^2*d2^3*t^2 - 2*a2^2*d2^3*t - a2*d1^4*t^2 + a2*d1^4*t - 2*a2*d1^2*d2^2*t^2 + 2*a2*d1^2*d2^2*t - a2*d2^4*t^2 + a2*d2^4*t

noncomputable def NXx (a1 a2 d1 d2 s t : ℝ) : ℝ := -a1^4*d1*s^2 + a1^4*d1*s + a1^3*d1^2*s^2 + 2*a1^3*d1^2*s*t - 2*a1^3*d1^2*s - a1^3*d1^2*t + a1^3*d2^2*s^2 - a1^3*d2^2*t - 2*a1^2*a2^2*d1*s^2 + 2*a1^2*a2^2*d1*s + 2*a1^2*a2*d1*d2*s*t - 2*a1^2*a2*d1*d2*s - 2*a1^2*d1^3*s*t + a1^2*d1^3*s - a1^2*d1^3*t^2 + 2*a1^2*d1^3*t - 2*a1^2*d1*d2^2*s*t + a1^2*d1*d2^2*s - a1^2*d1*d2^2*t^2 + 2*a1^2*d1*d2^2*t + a1*a2^2*d1^2*s^2 + 2*a1*a2^2*d1^2*s*t - 2*a1*a2^2*d1^2*s - a1*a2^2*d1^2*t + a1*a2^2*d2^2*s^2 - a1*a2^2*d2^2*t - 2*a1*a2*d1^2*d2*s*t + 2*a1*a2*d1^2*d2*t - 2*a1*a2*d2^3*s*t + 2*a1*a2*d2^3*t + a1*d1^4*t^2 - a1*d1^4*t + 2*a1*d1^2*d2^2*t^2 - 2*a1*d1^2*d2^2*t + a1*d2^4*t^2 - a1*d2^4*t - a2^4*d1*s^2 + a2^4*d1*s + 2*a2^3*d1*d2*s*t - 2*a2^3*d1*d2*s + a2^2*d1^3*s - a2^2*d1^3*t^2 + a2^2*d1*d2^2*s - a2^2*d1*d2^2*t^2

noncomputable def NXy (a1 a2 d1 d2 s t : ℝ) : ℝ := -a1^4*d2*s^2 + a1^4*d2*s + 2*a1^3*d1*d2*s*t - 2*a1^3*d1*d2*s - 2*a1^2*a2^2*d2*s^2 + 2*a1^2*a2^2*d2*s + a1^2*a2*d1^2*s^2 - a1^2*a2*d1^2*t + a1^2*a2*d2^2*s^2 + 2*a1^2*a2*d2^2*s*t - 2*a1^2*a2*d2^2*s - a1^2*a2*d2^2*t + a1^2*d1^2*d2*s - a1^2*d1^2*d2*t^2 + a1^2*d2^3*s - a1^2*d2^3*t^2 + 2*a1*a2^2*d1*d2*s*t - 2*a1*a2^2*d1*d2*s - 2*a1*a2*d1^3*s*t + 2*a1*a2*d1^3*t - 2*a1*a2*d1*d2^2*s*t + 2*a1*a2*d1*d2^2*t - a2^4*d2*s^2 + a2^4*d2*s + a2^3*d1^2*s^2 - a2^3*d1^2*t + a2^3*d2^2*s^2 + 2*a2^3*d2^2*s*t - 2*a2^3*d2^2*s - a2^3*d2^2*t - 2*a2^2*d1^2*d2*s*t + a2^2*d1^2*d2*s - a2^2*d1^2*d2*t^2 + 2*a2^2*d1^2*d2*t - 2*a2^2*d2^3*s*t + a2^2*d2^3*s - a2^2*d2^3*t^2 + 2*a2^2*d2^3*t + a2*d1^4*t^2 - a2*d1^4*t + 2*a2*d1^2*d2^2*t^2 - 2*a2*d1^2*d2^2*t + a2*d2^4*t^2 - a2*d2^4*t

noncomputable def NYx (a1 a2 d1 d2 s t : ℝ) : ℝ := -a1^4*d1*s^2 + a1^4*d1*s - 2*a1^3*a2*d2*s^2 + 2*a1^3*a2*d2*s + a1^3*d1^2*s^2 + 2*a1^3*d1^2*s*t - 2*a1^3*d1^2*s - a1^3*d1^2*t + a1^3*d2^2*s^2 - 2*a1^3*d2^2*s*t + 2*a1^3*d2^2*s - a1^3*d2^2*t + 8*a1^2*a2*d1*d2*s*t - 8*a1^2*a2*d1*d2*s - 2*a1^2*d1^3*s*t + a1^2*d1^3*s - a1^2*d1^3*t^2 + 2*a1^2*d1^3*t + 2*a1^2*d1*d2^2*s*t + a1^2*d1*d2^2*s - a1^2*d1*d2^2*t^2 - 2*a1^2*d1*d2^2*t - 2*a1*a2^3*d2*s^2 + 2*a1*a2^3*d2*s + a1*a2^2*d1^2*s^2 - 2*a1*a2^2*d1^2*s*t + 2*a1*a2^2*d1^2*s - a1*a2^2*d1^2*t + a1*a2^2*d2^2*s^2 + 2*a1*a2^2*d2^2*s*t - 2*a1*a2^2*d2^2*s - a1*a2^2*d2^2*t - 8*a1*a2*d1^2*d2*s*t + 8*a1*a2*d1^2*d2*t + a1*d1^4*t^2 - a1*d1^4*t - a1*d2^4*t^2 + a1*d2^4*t + a2^4*d1*s^2 - a2^4*d1*s + 2*a2^2*d1^3*s*t + a2^2*d1^3*s - a2^2*d1^3*t^2 - 2*a2^2*d1^3*t - 2*a2^2*d1*d2^2*s*t + a2^2*d1*d2^2*s - a2^2*d1*d2^2*t^2 + 2*a2^2*d1*d2^2*t + 2*a2*d1^3*d2*t^2 - 2*a2*d1^3*d2*t + 2*a2*d1*d2^3*t^2 - 2*a2*d1*d2^3*t

noncomputable def NYy (a1 a2 d1 d2 s t : ℝ) : ℝ := a1^4*d2*s^2 - a1^4*d2*s - 2*a1^3*a2*d1*s^2 + 2*a1^3*a2*d1*s + a1^2*a2*d1^2*s^2 + 2*a1^2*a2*d1^2*s*t - 2*a1^2*a2*d1^2*s - a1^2*a2*d1^2*t + a1^2*a2*d2^2*s^2 - 2*a1^2*a2*d2^2*s*t + 2*a1^2*a2*d2^2*s - a1^2*a2*d2^2*t - 2*a1^2*d1^2*d2*s*t + a1^2*d1^2*d2*s - a1^2*d1^2*d2*t^2 + 2*a1^2*d1^2*d2*t + 2*a1^2*d2^3*s*t + a1^2*d2^3*s - a1^2*d2^3*t^2 - 2*a1^2*d2^3*t - 2*a1*a2^3*d1*s^2 + 2*a1*a2^3*d1*s + 8*a1*a2^2*d1*d2*s*t - 8*a1*a2^2*d1*d2*s - 8*a1*a2*d1*d2^2*s*t + 8*a1*a2*d1*d2^2*t + 2*a1*d1^3*d2*t^2 - 2*a1*d1^3*d2*t + 2*a1*d1*d2^3*t^2 - 2*a1*d1*d2^3*t - a2^4*d2*s^2 + a2^4*d2*s + a2^3*d1^2*s^2 - 2*a2^3*d1^2*s*t + 2*a2^3*d1^2*s - a2^3*d1^2*t + a2^3*d2^2*s^2 + 2*a2^3*d2^2*s*t - 2*a2^3*d2^2*s - a2^3*d2^2*t + 2*a2^2*d1^2*d2*s*t + a2^2*d1^2*d2*s - a2^2*d1^2*d2*t^2 - 2*a2^2*d1^2*d2*t - 2*a2^2*d2^3*s*t + a2^2*d2^3*s - a2^2*d2^3*t^2 + 2*a2^2*d2^3*t - a2*d1^4*t^2 + a2*d1^4*t + a2*d2^4*t^2 - a2*d2^4*t

theorem mq_key (D p1 p2 q1 q2 r1 r2 u1 u2 : ℝ) (hD : D ≠ 0)
    (h : (p1 - q1)^2 + (p2 - q2)^2 = (r1 - u1)^2 + (r2 - u2)^2) :
    (p1 / D - q1 / D)^2 + (p2 / D - q2 / D)^2 = (r1 / D - u1 / D)^2 + (r2 / D - u2 / D)^2 := by
  rw [← sub_div, ← sub_div, ← sub_div, ← sub_div, div_pow, div_pow, div_pow, div_pow, ← add_div,
    ← add_div, h]

theorem mq_XE (a1 a2 d1 d2 s t : ℝ) (hD : MDz a1 a2 d1 d2 s t ≠ 0) :
    ((NXx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - 0 / (MDz a1 a2 d1 d2 s t))^2 + ((NXy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - 0 / (MDz a1 a2 d1 d2 s t))^2 =
    ((NZx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NZy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 := by
  apply mq_key _ _ _ _ _ _ _ _ _ hD
  simp only [NFx, NFy, NO1x, NO1y, NO2x, NO2y, NO3x, NO3y, NO4x, NO4y, NZx, NZy, NXx, NXy, NYx, NYy, MDz]
  ring

theorem mq_XO1 (a1 a2 d1 d2 s t : ℝ) (hD : MDz a1 a2 d1 d2 s t ≠ 0) :
    ((NXx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NXy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 =
    ((NZx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NZy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 := by
  apply mq_key _ _ _ _ _ _ _ _ _ hD
  simp only [NFx, NFy, NO1x, NO1y, NO2x, NO2y, NO3x, NO3y, NO4x, NO4y, NZx, NZy, NXx, NXy, NYx, NYy, MDz]
  ring

theorem mq_XO2 (a1 a2 d1 d2 s t : ℝ) (hD : MDz a1 a2 d1 d2 s t ≠ 0) :
    ((NXx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO2x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NXy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO2y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 =
    ((NZx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NZy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 := by
  apply mq_key _ _ _ _ _ _ _ _ _ hD
  simp only [NFx, NFy, NO1x, NO1y, NO2x, NO2y, NO3x, NO3y, NO4x, NO4y, NZx, NZy, NXx, NXy, NYx, NYy, MDz]
  ring

theorem mq_YF (a1 a2 d1 d2 s t : ℝ) (hD : MDz a1 a2 d1 d2 s t ≠ 0) :
    ((NYx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NFx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NYy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NFy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 =
    ((NZx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NZy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 := by
  apply mq_key _ _ _ _ _ _ _ _ _ hD
  simp only [NFx, NFy, NO1x, NO1y, NO2x, NO2y, NO3x, NO3y, NO4x, NO4y, NZx, NZy, NXx, NXy, NYx, NYy, MDz]
  ring

theorem mq_YO3 (a1 a2 d1 d2 s t : ℝ) (hD : MDz a1 a2 d1 d2 s t ≠ 0) :
    ((NYx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO3x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NYy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO3y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 =
    ((NZx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NZy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 := by
  apply mq_key _ _ _ _ _ _ _ _ _ hD
  simp only [NFx, NFy, NO1x, NO1y, NO2x, NO2y, NO3x, NO3y, NO4x, NO4y, NZx, NZy, NXx, NXy, NYx, NYy, MDz]
  ring

theorem mq_YO4 (a1 a2 d1 d2 s t : ℝ) (hD : MDz a1 a2 d1 d2 s t ≠ 0) :
    ((NYx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO4x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NYy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO4y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 =
    ((NZx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NZy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 := by
  apply mq_key _ _ _ _ _ _ _ _ _ hD
  simp only [NFx, NFy, NO1x, NO1y, NO2x, NO2y, NO3x, NO3y, NO4x, NO4y, NZx, NZy, NXx, NXy, NYx, NYy, MDz]
  ring

theorem mq_ZO2 (a1 a2 d1 d2 s t : ℝ) (hD : MDz a1 a2 d1 d2 s t ≠ 0) :
    ((NZx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO2x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NZy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO2y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 =
    ((NZx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NZy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 := by
  apply mq_key _ _ _ _ _ _ _ _ _ hD
  simp only [NFx, NFy, NO1x, NO1y, NO2x, NO2y, NO3x, NO3y, NO4x, NO4y, NZx, NZy, NXx, NXy, NYx, NYy, MDz]
  ring

theorem mq_ZO3 (a1 a2 d1 d2 s t : ℝ) (hD : MDz a1 a2 d1 d2 s t ≠ 0) :
    ((NZx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO3x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NZy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO3y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 =
    ((NZx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NZy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 := by
  apply mq_key _ _ _ _ _ _ _ _ _ hD
  simp only [NFx, NFy, NO1x, NO1y, NO2x, NO2y, NO3x, NO3y, NO4x, NO4y, NZx, NZy, NXx, NXy, NYx, NYy, MDz]
  ring

theorem mq_ZO4 (a1 a2 d1 d2 s t : ℝ) (hD : MDz a1 a2 d1 d2 s t ≠ 0) :
    ((NZx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO4x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NZy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO4y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 =
    ((NZx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NZy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NO1y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 := by
  apply mq_key _ _ _ _ _ _ _ _ _ hD
  simp only [NFx, NFy, NO1x, NO1y, NO2x, NO2y, NO3x, NO3y, NO4x, NO4y, NZx, NZy, NXx, NXy, NYx, NYy, MDz]
  ring

theorem mq_O1a (a1 a2 d1 d2 s t : ℝ) (hD : MDz a1 a2 d1 d2 s t ≠ 0) :
    ((NO1x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - 0 / (MDz a1 a2 d1 d2 s t))^2 + ((NO1y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - 0 / (MDz a1 a2 d1 d2 s t))^2 =
    ((NO1x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - a1 * (MDz a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NO1y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - a2 * (MDz a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 := by
  apply mq_key _ _ _ _ _ _ _ _ _ hD
  simp only [NFx, NFy, NO1x, NO1y, NO2x, NO2y, NO3x, NO3y, NO4x, NO4y, NZx, NZy, NXx, NXy, NYx, NYy, MDz]
  ring

theorem mq_O1b (a1 a2 d1 d2 s t : ℝ) (hD : MDz a1 a2 d1 d2 s t ≠ 0) :
    ((NO1x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - 0 / (MDz a1 a2 d1 d2 s t))^2 + ((NO1y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - 0 / (MDz a1 a2 d1 d2 s t))^2 =
    ((NO1x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - d1 * (MDz a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NO1y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - d2 * (MDz a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 := by
  apply mq_key _ _ _ _ _ _ _ _ _ hD
  simp only [NFx, NFy, NO1x, NO1y, NO2x, NO2y, NO3x, NO3y, NO4x, NO4y, NZx, NZy, NXx, NXy, NYx, NYy, MDz]
  ring

theorem mq_O2a (a1 a2 d1 d2 s t : ℝ) (hD : MDz a1 a2 d1 d2 s t ≠ 0) :
    ((NO2x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - 0 / (MDz a1 a2 d1 d2 s t))^2 + ((NO2y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - 0 / (MDz a1 a2 d1 d2 s t))^2 =
    ((NO2x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - s * a1 * (MDz a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NO2y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - s * a2 * (MDz a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 := by
  apply mq_key _ _ _ _ _ _ _ _ _ hD
  simp only [NFx, NFy, NO1x, NO1y, NO2x, NO2y, NO3x, NO3y, NO4x, NO4y, NZx, NZy, NXx, NXy, NYx, NYy, MDz]
  ring

theorem mq_O2b (a1 a2 d1 d2 s t : ℝ) (hD : MDz a1 a2 d1 d2 s t ≠ 0) :
    ((NO2x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - 0 / (MDz a1 a2 d1 d2 s t))^2 + ((NO2y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - 0 / (MDz a1 a2 d1 d2 s t))^2 =
    ((NO2x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - t * d1 * (MDz a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NO2y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - t * d2 * (MDz a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 := by
  apply mq_key _ _ _ _ _ _ _ _ _ hD
  simp only [NFx, NFy, NO1x, NO1y, NO2x, NO2y, NO3x, NO3y, NO4x, NO4y, NZx, NZy, NXx, NXy, NYx, NYy, MDz]
  ring

theorem mq_O3a (a1 a2 d1 d2 s t : ℝ) (hD : MDz a1 a2 d1 d2 s t ≠ 0) :
    ((NO3x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NFx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NO3y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NFy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 =
    ((NO3x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - a1 * (MDz a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NO3y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - a2 * (MDz a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 := by
  apply mq_key _ _ _ _ _ _ _ _ _ hD
  simp only [NFx, NFy, NO1x, NO1y, NO2x, NO2y, NO3x, NO3y, NO4x, NO4y, NZx, NZy, NXx, NXy, NYx, NYy, MDz]
  ring

theorem mq_O3b (a1 a2 d1 d2 s t : ℝ) (hD : MDz a1 a2 d1 d2 s t ≠ 0) :
    ((NO3x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NFx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NO3y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NFy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 =
    ((NO3x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - s * a1 * (MDz a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NO3y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - s * a2 * (MDz a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 := by
  apply mq_key _ _ _ _ _ _ _ _ _ hD
  simp only [NFx, NFy, NO1x, NO1y, NO2x, NO2y, NO3x, NO3y, NO4x, NO4y, NZx, NZy, NXx, NXy, NYx, NYy, MDz]
  ring

theorem mq_O4a (a1 a2 d1 d2 s t : ℝ) (hD : MDz a1 a2 d1 d2 s t ≠ 0) :
    ((NO4x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NFx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NO4y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NFy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 =
    ((NO4x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - t * d1 * (MDz a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NO4y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - t * d2 * (MDz a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 := by
  apply mq_key _ _ _ _ _ _ _ _ _ hD
  simp only [NFx, NFy, NO1x, NO1y, NO2x, NO2y, NO3x, NO3y, NO4x, NO4y, NZx, NZy, NXx, NXy, NYx, NYy, MDz]
  ring

theorem mq_O4b (a1 a2 d1 d2 s t : ℝ) (hD : MDz a1 a2 d1 d2 s t ≠ 0) :
    ((NO4x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NFx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NO4y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - (NFy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 =
    ((NO4x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - d1 * (MDz a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 + ((NO4y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) - d2 * (MDz a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))^2 := by
  apply mq_key _ _ _ _ _ _ _ _ _ hD
  simp only [NFx, NFy, NO1x, NO1y, NO2x, NO2y, NO3x, NO3y, NO4x, NO4y, NZx, NZy, NXx, NXy, NYx, NYy, MDz]
  ring

theorem mq_sq {P Q R : EuclideanSpace ℝ (Fin 2)} (h : dist P Q = dist P R) :
    (P 0 - Q 0)^2 + (P 1 - Q 1)^2 = (P 0 - R 0)^2 + (P 1 - R 1)^2 := by
  rw [mq_dist, mq_dist] at h
  exact (Real.sqrt_inj (by positivity) (by positivity)).1 h

theorem mq_uniq (q1 q2 r1 r2 x y x' y' : ℝ) (hdet : q1 * r2 - q2 * r1 ≠ 0)
    (h1 : x^2 + y^2 = (x - q1)^2 + (y - q2)^2) (h2 : x^2 + y^2 = (x - r1)^2 + (y - r2)^2)
    (h1' : x'^2 + y'^2 = (x' - q1)^2 + (y' - q2)^2)
    (h2' : x'^2 + y'^2 = (x' - r1)^2 + (y' - r2)^2) :
    x = x' ∧ y = y' := by
  have e1 : (x - x') * q1 + (y - y') * q2 = 0 := by linear_combination (h1 - h1') / 2
  have e2 : (x - x') * r1 + (y - y') * r2 = 0 := by linear_combination (h2 - h2') / 2
  have u : (x - x') * (q1 * r2 - q2 * r1) = 0 := by linear_combination r2 * e1 - q2 * e2
  have v : (y - y') * (q1 * r2 - q2 * r1) = 0 := by linear_combination q1 * e2 - r1 * e1
  constructor
  · have := (mul_eq_zero.1 u).resolve_right hdet; linarith
  · have := (mul_eq_zero.1 v).resolve_right hdet; linarith

theorem OMA.solution : type_of% @OMA.S_mo_477497.main := by
  intro A B C D E F O₁ O₂ O₃ O₄ hEAB hECD hFAD hFBC iEAD iEBC iFAB iFCD hO1 hO2 hO3 hO4
  obtain ⟨r, hr0, hr1⟩ := mq_line hEAB
  obtain ⟨q, hq0, hq1⟩ := mq_line hECD
  obtain ⟨l, hl0, hl1⟩ := mq_line hFAD
  obtain ⟨m, hm0, hm1⟩ := mq_line hFBC
  have k1 := mq_cross _ _ _ iEAD
  have k2 := mq_cross _ _ _ iEBC
  have k3 := mq_cross _ _ _ iFAB
  have k4 := mq_cross _ _ _ iFCD
  obtain ⟨a1, hA0⟩ : ∃ v : ℝ, A 0 = E 0 + v := ⟨A 0 - E 0, by ring⟩
  obtain ⟨a2, hA1⟩ : ∃ v : ℝ, A 1 = E 1 + v := ⟨A 1 - E 1, by ring⟩
  obtain ⟨d1, hD0⟩ : ∃ v : ℝ, D 0 = E 0 + v := ⟨D 0 - E 0, by ring⟩
  obtain ⟨d2, hD1⟩ : ∃ v : ℝ, D 1 = E 1 + v := ⟨D 1 - E 1, by ring⟩
  have hk : a1 * d2 - a2 * d1 ≠ 0 := by
    intro h; apply k1; rw [hA0, hA1, hD0, hD1]; linear_combination h
  have hr : r ≠ 0 := by
    rintro rfl
    apply hk
    have e0 : a1 = 0 := by linear_combination -hr0 - hA0
    have e1 : a2 = 0 := by linear_combination -hr1 - hA1
    rw [e0, e1]; ring
  have hq : q - 1 ≠ 0 := by
    intro hq1'
    have hq' : q = 1 := by linear_combination hq1'
    subst hq'
    apply hk
    have e0 : d1 = 0 := by linear_combination -hq0 - hD0
    have e1 : d2 = 0 := by linear_combination -hq1 - hD1
    rw [e0, e1]; ring
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (r - 1) / r := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = q / (q - 1) := ⟨_, rfl⟩
  have hsr : s * r = r - 1 := by rw [hs]; field_simp
  have htq : t * (q - 1) = q := by rw [ht]; field_simp
  have hB0 : B 0 = E 0 + s * a1 := by
    apply mul_left_cancel₀ hr
    linear_combination -hr0 + (r - 1) * hA0 - a1 * hsr
  have hB1 : B 1 = E 1 + s * a2 := by
    apply mul_left_cancel₀ hr
    linear_combination -hr1 + (r - 1) * hA1 - a2 * hsr
  have hC0 : C 0 = E 0 + t * d1 := by
    apply mul_left_cancel₀ hq
    linear_combination hq0 + q * hD0 - d1 * htq
  have hC1 : C 1 = E 1 + t * d2 := by
    apply mul_left_cancel₀ hq
    linear_combination hq1 + q * hD1 - d2 * htq
  rw [hA0, hD0] at hl0
  rw [hA1, hD1] at hl1
  rw [hB0, hC0] at hm0
  rw [hB1, hC1] at hm1
  have e0 : (1 - l - s + m * s) * a1 + (l - m * t) * d1 = 0 := by linear_combination hm0 - hl0
  have e1 : (1 - l - s + m * s) * a2 + (l - m * t) * d2 = 0 := by linear_combination hm1 - hl1
  have hc1 : 1 - l - s + m * s = 0 := by
    have : (1 - l - s + m * s) * (a1 * d2 - a2 * d1) = 0 := by linear_combination d2 * e0 - d1 * e1
    exact (mul_eq_zero.1 this).resolve_right hk
  have hc2 : l - m * t = 0 := by
    have : (l - m * t) * (a1 * d2 - a2 * d1) = 0 := by linear_combination a1 * e1 - a2 * e0
    exact (mul_eq_zero.1 this).resolve_right hk
  have hst : s - t ≠ 0 := by
    intro h0
    have hs1 : s = 1 := by linear_combination -hc1 - hc2 + m * h0
    apply k3
    rw [hB0, hB1, hA0, hA1, hs1]
    ring
  have hl' : l * (s - t) = t * (s - 1) := by linear_combination s * hc2 + t * hc1
  have hD : (MDz a1 a2 d1 d2 s t) ≠ 0 := by
    simp only [MDz]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hst) (pow_ne_zero 2 hk)
  have hF0 : F 0 = (E 0 + (NFx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)) := by
    have : (NFx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) = a1 + l * (d1 - a1) := by
      rw [div_eq_iff hD]
      simp only [NFx, MDz]
      linear_combination (-(d1 - a1) * 4 * (a1 * d2 - a2 * d1)^2) * hl'
    rw [this, hl0]; ring
  have hF1 : F 1 = (E 1 + (NFy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)) := by
    have : (NFy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t) = a2 + l * (d2 - a2) := by
      rw [div_eq_iff hD]
      simp only [NFy, MDz]
      linear_combination (-(d2 - a2) * 4 * (a1 * d2 - a2 * d1)^2) * hl'
    rw [this, hl1]; ring
  have hU1 := mq_uniq (A 0 - E 0) (A 1 - E 1) (D 0 - E 0) (D 1 - E 1) (O₁ 0 - E 0) (O₁ 1 - E 1) ((E 0 + (NO1x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)) - E 0) ((E 1 + (NO1y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)) - E 1) (by exact k1)
    (by have := mq_sq hO1.1; linear_combination this)
    (by have := mq_sq hO1.2; linear_combination this)
    (by
      have := mq_O1a a1 a2 d1 d2 s t hD
      simp only [mul_div_cancel_right₀ _ hD] at this
      rw [hA0, hA1]
      linear_combination this)
    (by
      have := mq_O1b a1 a2 d1 d2 s t hD
      simp only [mul_div_cancel_right₀ _ hD] at this
      rw [hD0, hD1]
      linear_combination this)
  have hO1x : O₁ 0 = (E 0 + (NO1x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)) := by linarith [hU1.1]
  have hO1y : O₁ 1 = (E 1 + (NO1y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)) := by linarith [hU1.2]
  have hU2 := mq_uniq (B 0 - E 0) (B 1 - E 1) (C 0 - E 0) (C 1 - E 1) (O₂ 0 - E 0) (O₂ 1 - E 1) ((E 0 + (NO2x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)) - E 0) ((E 1 + (NO2y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)) - E 1) (by exact k2)
    (by have := mq_sq hO2.1; linear_combination this)
    (by have := mq_sq hO2.2; linear_combination this)
    (by
      have := mq_O2a a1 a2 d1 d2 s t hD
      simp only [mul_div_cancel_right₀ _ hD] at this
      rw [hB0, hB1]
      linear_combination this)
    (by
      have := mq_O2b a1 a2 d1 d2 s t hD
      simp only [mul_div_cancel_right₀ _ hD] at this
      rw [hC0, hC1]
      linear_combination this)
  have hO2x : O₂ 0 = (E 0 + (NO2x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)) := by linarith [hU2.1]
  have hO2y : O₂ 1 = (E 1 + (NO2y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)) := by linarith [hU2.2]
  have hU3 := mq_uniq (A 0 - F 0) (A 1 - F 1) (B 0 - F 0) (B 1 - F 1) (O₃ 0 - F 0) (O₃ 1 - F 1) ((E 0 + (NO3x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)) - F 0) ((E 1 + (NO3y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)) - F 1) (by exact k3)
    (by have := mq_sq hO3.1; linear_combination this)
    (by have := mq_sq hO3.2; linear_combination this)
    (by
      have := mq_O3a a1 a2 d1 d2 s t hD
      simp only [mul_div_cancel_right₀ _ hD] at this
      rw [hF0, hF1, hA0, hA1]
      linear_combination this)
    (by
      have := mq_O3b a1 a2 d1 d2 s t hD
      simp only [mul_div_cancel_right₀ _ hD] at this
      rw [hF0, hF1, hB0, hB1]
      linear_combination this)
  have hO3x : O₃ 0 = (E 0 + (NO3x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)) := by linarith [hU3.1]
  have hO3y : O₃ 1 = (E 1 + (NO3y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)) := by linarith [hU3.2]
  have hU4 := mq_uniq (C 0 - F 0) (C 1 - F 1) (D 0 - F 0) (D 1 - F 1) (O₄ 0 - F 0) (O₄ 1 - F 1) ((E 0 + (NO4x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)) - F 0) ((E 1 + (NO4y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)) - F 1) (by exact k4)
    (by have := mq_sq hO4.1; linear_combination this)
    (by have := mq_sq hO4.2; linear_combination this)
    (by
      have := mq_O4a a1 a2 d1 d2 s t hD
      simp only [mul_div_cancel_right₀ _ hD] at this
      rw [hF0, hF1, hC0, hC1]
      linear_combination this)
    (by
      have := mq_O4b a1 a2 d1 d2 s t hD
      simp only [mul_div_cancel_right₀ _ hD] at this
      rw [hF0, hF1, hD0, hD1]
      linear_combination this)
  have hO4x : O₄ 0 = (E 0 + (NO4x a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)) := by linarith [hU4.1]
  have hO4y : O₄ 1 = (E 1 + (NO4y a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)) := by linarith [hU4.2]
  refine ⟨WithLp.toLp 2 ![(E 0 + (NXx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)), (E 1 + (NXy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))], WithLp.toLp 2 ![(E 0 + (NYx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)), (E 1 + (NYy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))], WithLp.toLp 2 ![(E 0 + (NZx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)), (E 1 + (NZy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))], dist (WithLp.toLp 2 ![(E 0 + (NZx a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t)), (E 1 + (NZy a1 a2 d1 d2 s t) / (MDz a1 a2 d1 d2 s t))] : EuclideanSpace ℝ (Fin 2)) O₁, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · rw [mq_dist, mq_dist]
    congr 1
    have := mq_XE a1 a2 d1 d2 s t hD
    try simp only [mul_div_cancel_right₀ _ hD] at this
    try simp only [WithLp.ofLp_toLp, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hO1x, hO1y]
    linear_combination this
  · rw [mq_dist, mq_dist]
    congr 1
    have := mq_XO1 a1 a2 d1 d2 s t hD
    try simp only [mul_div_cancel_right₀ _ hD] at this
    try simp only [WithLp.ofLp_toLp, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hO1x, hO1y]
    linear_combination this
  · rw [mq_dist, mq_dist]
    congr 1
    have := mq_XO2 a1 a2 d1 d2 s t hD
    try simp only [mul_div_cancel_right₀ _ hD] at this
    try simp only [WithLp.ofLp_toLp, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hO2x, hO2y, hO1x, hO1y]
    linear_combination this
  · rw [mq_dist, mq_dist]
    congr 1
    have := mq_YF a1 a2 d1 d2 s t hD
    try simp only [mul_div_cancel_right₀ _ hD] at this
    try simp only [WithLp.ofLp_toLp, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hF0, hF1, hO1x, hO1y]
    linear_combination this
  · rw [mq_dist, mq_dist]
    congr 1
    have := mq_YO3 a1 a2 d1 d2 s t hD
    try simp only [mul_div_cancel_right₀ _ hD] at this
    try simp only [WithLp.ofLp_toLp, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hO3x, hO3y, hO1x, hO1y]
    linear_combination this
  · rw [mq_dist, mq_dist]
    congr 1
    have := mq_YO4 a1 a2 d1 d2 s t hD
    try simp only [mul_div_cancel_right₀ _ hD] at this
    try simp only [WithLp.ofLp_toLp, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hO4x, hO4y, hO1x, hO1y]
    linear_combination this
  · rw [mq_dist, mq_dist]
    congr 1
    have := mq_ZO2 a1 a2 d1 d2 s t hD
    try simp only [mul_div_cancel_right₀ _ hD] at this
    try simp only [WithLp.ofLp_toLp, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hO2x, hO2y, hO1x, hO1y]
    linear_combination this
  · rw [mq_dist, mq_dist]
    congr 1
    have := mq_ZO3 a1 a2 d1 d2 s t hD
    try simp only [mul_div_cancel_right₀ _ hD] at this
    try simp only [WithLp.ofLp_toLp, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hO3x, hO3y, hO1x, hO1y]
    linear_combination this
  · rw [mq_dist, mq_dist]
    congr 1
    have := mq_ZO4 a1 a2 d1 d2 s t hD
    try simp only [mul_div_cancel_right₀ _ hD] at this
    try simp only [WithLp.ofLp_toLp, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hO4x, hO4y, hO1x, hO1y]
    linear_combination this
