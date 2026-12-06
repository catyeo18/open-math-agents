import OMAStatements.S_arxiv_2607_08473
import Mathlib

namespace OMA.P_arxiv_2607_08473

lemma e3_eq (x y z : ℂ) (hx : x ≠ 0) (hy1 : y ≠ 1) (hz : z ≠ 0) :
    x * ((x - 1) / x) * (1 / (1 - y)) * z * ((z - 1) / z) =
      (x - 1) * (z - 1) / (1 - y) := by
  have hy' : (1 : ℂ) - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  field_simp

lemma e2_eq (x y z : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hz1 : z ≠ 1) :
    (1 / (1 - x) ^ 2) * ((x - 1) / x) * (1 / (1 - y)) *
      ((y - 1) ^ 2 / y ^ 2) * (1 / (1 - z) ^ 2) * ((z - 1) / z) =
      (1 - y) / ((1 - x) * (1 - z) * (x * y ^ 2 * z)) := by
  have hx' : (1 : ℂ) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have hy' : (1 : ℂ) - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have hz' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have hx'' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hy'' : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
  have hz'' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp
  ring

theorem solution_main : type_of% @OMA.S_arxiv_2607_08473.main := by
  intro x y z hx hy hz hx1 hy1 hz1
  have hx' : (1 : ℂ) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have hy' : (1 : ℂ) - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have hz' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  refine ⟨?_, ?_⟩
  · unfold OMA.S_arxiv_2607_08473.m007EdgeEquations
    rw [e3_eq x y z hx hy1 hz, e2_eq x y z hx hy hz hx1 hy1 hz1]
    constructor
    · rintro ⟨h1, _, h3⟩
      refine ⟨h1, ?_⟩
      rw [div_eq_one_iff_eq hy'] at h3
      linear_combination h3
    · rintro ⟨h1, h2⟩
      have h3 : (x - 1) * (z - 1) = 1 - y := by linear_combination h2
      refine ⟨h1, ?_, ?_⟩
      · rw [h1, mul_one, div_eq_one_iff_eq (mul_ne_zero hx' hz')]
        linear_combination -h2
      · rw [div_eq_one_iff_eq hy']
        exact h3
  · intro h1 h2 a b ha hb hc
    have hb' : b = -(2 * x * z) * a := by linear_combination hb
    subst hb'
    have ha0 : a = 0 := by
      by_contra hne
      have q1 : y * z = 2 * x * z * (z - 1) := by
        apply mul_left_cancel₀ hne
        linear_combination ha
      have q2 : x * y = 2 * x * z * (x - 1) := by
        apply mul_left_cancel₀ hne
        linear_combination hc
      have r1 : y = 2 * x * (z - 1) := by
        apply mul_right_cancel₀ hz
        linear_combination q1
      have r2 : y = 2 * z * (x - 1) := by
        apply mul_left_cancel₀ hx
        linear_combination q2
      have hxz : x = z := by linear_combination (r1 - r2) / 2
      subst hxz
      have h4 : x * (3 * x - 4) = 0 := by linear_combination h2 - r1
      rcases mul_eq_zero.mp h4 with h | h
      · exact hx h
      · have hx43 : x = 4 / 3 := by linear_combination h / 3
        subst hx43
        have hy89 : y = 8 / 9 := by rw [r1]; norm_num
        subst hy89
        norm_num at h1
    subst ha0
    simp

end OMA.P_arxiv_2607_08473

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08473.main :=
  OMA.P_arxiv_2607_08473.solution_main
