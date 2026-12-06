import OMAStatements.S_arxiv_2205_11167
import Mathlib

open OMA.S_arxiv_2205_11167 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_11167.main := by
  intro x h
  unfold OnIdealFordBoundary at h
  have h1 : ((⌊x / 2⌋ : ℤ) : ℝ) ≤ x / 2 := Int.floor_le _
  have h2 : x / 2 < ((⌊x / 2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hA := h ⌊x / 2⌋ sphereB (by simp [spinalSpheres])
  have hB := h ⌊x / 2⌋ ⟨2, 0, 0, 4⟩ (by simp [spinalSpheres])
  simp only [SpinalSphere.Exterior, sphereB] at hA hB
  generalize ((⌊x / 2⌋ : ℤ) : ℝ) = c at h1 h2 hA hB
  have hu0 : 0 ≤ x - 2 * c := by linarith
  have hu2 : x - 2 * c < 2 := by linarith
  generalize x - 2 * c = u at hu0 hu2 hA hB
  by_cases hu : u < 1
  · have e1 : (u - 1) ^ 2 ≤ 1 := by nlinarith
    have e2 : u ^ 2 ≤ 1 := by nlinarith
    have e3 : ((u - 1) ^ 2 + (0 - 1) ^ 2) ^ 2 ≤ 4 := by
      have : 0 ≤ (u - 1) ^ 2 := sq_nonneg _
      nlinarith
    have e4 : (0 + 4 * c * 0 - 0 + 2 * (0 * 1 - u * 1)) ^ 2 = 4 * u ^ 2 := by ring
    linarith
  · have e1 : (u - 2) ^ 2 ≤ 1 := by nlinarith
    have e3 : ((u - 2) ^ 2 + (0 - 0) ^ 2) ^ 2 ≤ 1 := by
      have : 0 ≤ (u - 2) ^ 2 := sq_nonneg _
      nlinarith
    have e4 : (0 + 4 * c * 0 - 0 + 2 * (0 * 2 - u * 0)) ^ 2 = 0 := by ring
    linarith
