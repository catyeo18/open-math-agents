import OMAStatements.S_mo_139639
import Mathlib

namespace OMA.P_mo_139639

private lemma main_proof :
    ∀ (a c b₁ b₂ b₃ b₄ : ℝ), a ≠ c →
      let l := (b₄ - b₁) / (a - c)
      let u := (b₃ - b₂) / (a - c)
      (∃ x y : ℤ, (y : ℝ) < a * x + b₁ ∧ a * x + b₂ < y ∧
        (y : ℝ) < c * x + b₃ ∧ c * x + b₄ < y) ↔
        ∃ x ∈ Finset.Icc (⌊min l u⌋ + 1) (⌈max l u⌉ - 1),
          ((⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 : ℤ) : ℝ) <
            min (a * x + b₁) (c * x + b₃) := by
  intro a c b₁ b₂ b₃ b₄ hac
  dsimp only
  set l : ℝ := (b₄ - b₁) / (a - c)
  set u : ℝ := (b₃ - b₂) / (a - c)
  constructor
  · rintro ⟨x, y, h1, h2, h3, h4⟩
    have hmax_lt_y : max (a * x + b₂) (c * x + b₄) < (y : ℝ) := max_lt h2 h4
    have hy_lt_min : (y : ℝ) < min (a * x + b₁) (c * x + b₃) := lt_min h1 h3
    have hfl_lt_y : ⌊max (a * x + b₂) (c * x + b₄)⌋ < y := Int.floor_lt.mpr hmax_lt_y
    have hfl1_le_y : ((⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 : ℤ) : ℝ) ≤ (y : ℝ) := by
      exact_mod_cast (Int.add_one_le_iff.mpr hfl_lt_y)
    have hlt1 : b₄ - b₁ < (a - c) * (x : ℝ) := by linarith
    have hlt2 : (a - c) * (x : ℝ) < b₃ - b₂ := by linarith
    have hmin_lt_x : min l u < (x : ℝ) := by
      rcases lt_or_gt_of_ne hac with hlt | hgt
      · have hneg : a - c < 0 := sub_neg.mpr hlt
        have hu_lt : u < (x : ℝ) := by
          rw [div_lt_iff_of_neg hneg]
          linarith
        exact lt_of_le_of_lt (min_le_right l u) hu_lt
      · have hpos : 0 < a - c := sub_pos.mpr hgt
        have hl_lt : l < (x : ℝ) := by
          rw [div_lt_iff₀ hpos]
          linarith
        exact lt_of_le_of_lt (min_le_left l u) hl_lt
    have hx_lt_max : (x : ℝ) < max l u := by
      rcases lt_or_gt_of_ne hac with hlt | hgt
      · have hneg : a - c < 0 := sub_neg.mpr hlt
        have hx_lt_l : (x : ℝ) < l := by
          rw [lt_div_iff_of_neg hneg]
          linarith
        exact lt_of_lt_of_le hx_lt_l (le_max_left l u)
      · have hpos : 0 < a - c := sub_pos.mpr hgt
        have hx_lt_u : (x : ℝ) < u := by
          rw [lt_div_iff₀ hpos]
          linarith
        exact lt_of_lt_of_le hx_lt_u (le_max_right l u)
    have hx_ge : ⌊min l u⌋ + 1 ≤ x := Int.add_one_le_iff.mpr (Int.floor_lt.mpr hmin_lt_x)
    have hx_le : x ≤ ⌈max l u⌉ - 1 := by
      have : x < ⌈max l u⌉ := Int.lt_ceil.mpr hx_lt_max
      omega
    exact ⟨x, Finset.mem_Icc.mpr ⟨hx_ge, hx_le⟩, lt_of_le_of_lt hfl1_le_y hy_lt_min⟩
  · rintro ⟨x, _, hx⟩
    let y : ℤ := ⌊max (a * x + b₂) (c * x + b₄)⌋ + 1
    have hlow : max (a * x + b₂) (c * x + b₄) < (y : ℝ) := by
      simp only [y, Int.cast_add, Int.cast_one]
      exact Int.lt_floor_add_one _
    have hhigh : (y : ℝ) < min (a * x + b₁) (c * x + b₃) := hx
    exact ⟨x, y, (lt_min_iff.mp hhigh).1, (max_lt_iff.mp hlow).1,
      (lt_min_iff.mp hhigh).2, (max_lt_iff.mp hlow).2⟩

end OMA.P_mo_139639

theorem OMA.solution : type_of% @OMA.S_mo_139639.main :=
  OMA.P_mo_139639.main_proof
